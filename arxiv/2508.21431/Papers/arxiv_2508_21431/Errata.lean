module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "An Optimistic Gradient Tracking Method for Distributed Minimax
   Optimization", arXiv:2508.21431 (v1), https://arxiv.org/abs/2508.21431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21431.Defs
public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevProtocol

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Source Discrepancies in DOGT and ADOGT

This module formalizes compiling counterexamples on canonical real Hilbert spaces and doubly
stochastic gossip matrices for eight quantitative and structural discrepancies in Yan Huang,
Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *An Optimistic Gradient Tracking Method for
Distributed Minimax Optimization* (`arXiv:2508.21431v1`), proved under standard Lean axioms. Every
witness explicitly satisfies the standing and local hypotheses of the corresponding source
statement.

## Main declarations

- **Surrogate dual regularization sign**: `erratum_surrogate_not_concave` shows that the literal
  positive dual quadratic term in `sourceSurrogateObj` destroys concavity in `y`, renders the
  objective unbounded above, and precludes any saddle point.
- **Joint smoothness factor**: `erratum_smoothness_joint_factor` exhibits a strongly
  convex-concave, jointly `1`-smooth quadratic objective whose stacked saddle gradient violates
  the squared Lipschitz constant `1 ^ 2` (`5 < 149 / 25`).
- **Iterate gap bound and matrix operator norm**: `erratum_lem_z_iter_gap_opnorm_gt_two` refutes
  `‖W - I‖₂² ≤ 2` on `Matrix.nearBipartiteGossipFin2`, and `erratum_lem_z_iter_gap` shows that the
  un-repaired iterate-gap inequality fails at `k = 0` (`229 / 25 < 7921 / 800`).
- **Consensus contraction**: `erratum_lem_cons` shows that the un-repaired consensus inequality
  fails at `k = 1` on a symmetric positive semidefinite doubly stochastic matrix.
- **Gradient-tracking contraction**: `erratum_lem_track` shows that the un-repaired
  gradient-tracking inequality fails at `k = 0` under the stated stepsize bounds.
- **Optimality gap and saddle lower bound**: `erratum_lem_opt` refutes the un-repaired optimality
  gap inequality at `k = 0` (`-13 / 4096 < 0`) on a positive-gap symmetric PSD doubly stochastic
  matrix under the literal step-size bound, and `erratum_lem_opt_saddle_lower_bound` refutes the
  minimization-type quadratic lower bound `f(z̄) - f(z*) ≥ (μ / 2) ‖z̄ - z*‖²` for saddle
  objectives.
- **DOGT Lyapunov contraction**: `sourceLyapC1`, `sourceLyapC2`, `sourceDogtLyapunov`, and
  `erratum_thm_dogt` show that the un-repaired Lyapunov functional can strictly increase in one
  DOGT iteration under the stated stepsize condition.
- **Accelerated gossip protocol**: `erratum_acc_nonpsd`, `erratum_acc_psd_bound_fail`, and
  `erratum_acc_psd_half_fail` establish that symmetric doubly stochastic matrices with negative
  eigenvalues can expand past `1` under `Matrix.liuMorseMatrix`, and that even on symmetric PSD
  doubly stochastic matrices the stated exponential bound and the `1 - ρ_M ≥ 1 / 2` bound fail at
  the prescribed round count `T`.
-/

public section

namespace Papers.arxiv_2508_21431

open scoped BigOperators InnerProductSpace

/-! ### 1. Private Helpers for Quadratic Objectives and Two-Node Consensus Systems -/

section PrivateHelpers

private lemma strongConvexOn_quad (μ a b₀ c₀ : ℝ) (hμa : μ ≤ a) :
    StrongConvexOn Set.univ μ (fun x : ℝ ↦ (a / 2) * x ^ 2 + b₀ * x + c₀) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hdiff :
      s * ((a / 2) * x ^ 2 + b₀ * x + c₀ - μ / 2 * x ^ 2) +
          t * ((a / 2) * y ^ 2 + b₀ * y + c₀ - μ / 2 * y ^ 2) -
        ((a / 2) * (s * x + t * y) ^ 2 + b₀ * (s * x + t * y) + c₀ -
          μ / 2 * (s * x + t * y) ^ 2) =
        ((a - μ) / 2) * (s * t) * (x - y) ^ 2 := by
    have ht_eq : t = 1 - s := by linarith
    rw [ht_eq]; ring
  have haμ : 0 ≤ (a - μ) / 2 := by linarith
  nlinarith [mul_nonneg (mul_nonneg haμ (mul_nonneg hs ht)) (sq_nonneg (x - y))]

private lemma strongConcaveOn_quad (μ c b₀ c₀ : ℝ) (hμc : μ ≤ c) :
    StrongConcaveOn Set.univ μ (fun y : ℝ ↦ -(c / 2) * y ^ 2 + b₀ * y + c₀) := by
  have hneg : StrongConcaveOn Set.univ μ (-fun y : ℝ ↦ (c / 2) * y ^ 2 + (-b₀) * y + (-c₀)) :=
    (strongConvexOn_quad μ c (-b₀) (-c₀) hμc).neg
  convert hneg using 1
  funext y; simp only [Pi.neg_apply]; ring

private lemma isStronglyConvexConcave_quad (μ a b c d e r : ℝ)
    (hμ : 0 < μ) (hμa : μ ≤ a) (hμc : μ ≤ c) :
    IsStronglyConvexConcave μ
      (fun x y : ℝ ↦ (a / 2) * x ^ 2 + b * x * y - (c / 2) * y ^ 2 + d * x + e * y + r) := by
  rw [isStronglyConvexConcave_iff]
  refine ⟨hμ, fun y ↦ ?_, fun x ↦ ?_⟩
  · convert strongConvexOn_quad μ a (b * y + d) (-(c / 2) * y ^ 2 + e * y + r) hμa using 1
    funext x; ring
  · convert strongConcaveOn_quad μ c (b * x + e) ((a / 2) * x ^ 2 + d * x + r) hμc using 1
    funext y; ring

private lemma hasFDerivAt_quad_real (a b₀ c₀ x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ (a / 2) * t ^ 2 + b₀ * t + c₀) (innerSL ℝ (a * x + b₀)) x := by
  have hsq : HasFDerivAt (fun t : ℝ ↦ t * t)
      (x • ContinuousLinearMap.id ℝ ℝ + x • ContinuousLinearMap.id ℝ ℝ) x :=
    (hasFDerivAt_id x).mul (hasFDerivAt_id x)
  have h1 : HasFDerivAt (fun t : ℝ ↦ (a / 2) * (t * t) + b₀ * t + c₀)
      ((a / 2) • (x • ContinuousLinearMap.id ℝ ℝ + x • ContinuousLinearMap.id ℝ ℝ) +
        b₀ • ContinuousLinearMap.id ℝ ℝ + 0) x :=
    ((hsq.const_mul (a / 2)).add ((hasFDerivAt_id x).const_mul b₀)).add (hasFDerivAt_const c₀ x)
  have hfun : (fun t : ℝ ↦ (a / 2) * (t * t) + b₀ * t + c₀) =
      (fun t : ℝ ↦ (a / 2) * t ^ 2 + b₀ * t + c₀) := by funext t; ring
  rw [hfun] at h1
  refine h1.congr_fderiv ?_
  ext; simp [innerSL_apply_apply]; ring

private lemma hasJointLipschitzGrad_quad (L a b c d e r : ℝ) (hL : 0 < L)
    (hx : a ^ 2 + b ^ 2 ≤ L ^ 2) (hy : b ^ 2 + c ^ 2 ≤ L ^ 2) :
    HasJointLipschitzGrad L
      (fun x y : ℝ ↦ (a / 2) * x ^ 2 + b * x * y - (c / 2) * y ^ 2 + d * x + e * y + r)
      (fun x y : ℝ ↦ a * x + b * y + d) (fun x y : ℝ ↦ b * x - c * y + e) := by
  rw [hasJointLipschitzGrad_iff]
  refine ⟨hL, fun x y ↦ ?_, fun x y ↦ ?_, fun x x' y y' ↦ ?_, fun x x' y y' ↦ ?_⟩
  · convert hasFDerivAt_quad_real a (b * y + d) (-(c / 2) * y ^ 2 + e * y + r) x using 1
    · funext x'; ring
    · congr 1; ring
  · convert hasFDerivAt_quad_real (-c) (b * x + e) ((a / 2) * x ^ 2 + d * x + r) y using 1
    · funext y'; ring
    · congr 1; ring
  · simp only [Real.norm_eq_abs, sq_abs]
    have hcs : ((a * x + b * y + d) - (a * x' + b * y' + d)) ^ 2 ≤
        (a ^ 2 + b ^ 2) * ((x - x') ^ 2 + (y - y') ^ 2) := by
      nlinarith [sq_nonneg (a * (y - y') - b * (x - x'))]
    nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
  · simp only [Real.norm_eq_abs, sq_abs]
    have hcs : ((b * x - c * y + e) - (b * x' - c * y' + e)) ^ 2 ≤
        (b ^ 2 + c ^ 2) * ((x - x') ^ 2 + (y - y') ^ 2) := by
      nlinarith [sq_nonneg (b * (y - y') + c * (x - x'))]
    nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]

private lemma symGossipFin2_isSymm (p q : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma symGossipFin2_mem_doublyStochastic {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q) ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.of_apply]; split_ifs <;> linarith
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> linarith
  · fin_cases j <;> simp [Fin.sum_univ_two] <;> linarith

private lemma symGossipFin2_sub_completeConsensus {p q : ℝ} (hpq : p + q = 1) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q) - Matrix.completeConsensus (Fin 2) =
      (p - q : ℝ) • Matrix.consensusProjMatrix (Fin 2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.completeConsensus_apply, Matrix.consensusProjMatrix_apply] <;> linarith

private lemma symGossipFin2_spectralGapSq {p q : ℝ} (hpq : p + q = 1) :
    spectralGapSq (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q) = (p - q) ^ 2 := by
  rw [spectralGapSq_def, symGossipFin2_sub_completeConsensus hpq, map_smul, norm_smul,
    Matrix.l2OpNorm_consensusProjMatrix, Real.norm_eq_abs, mul_one, sq_abs]

private lemma symGossipFin2_hasConsensusGap {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) :
    HasConsensusGap (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q) := by
  rw [hasConsensusGap_iff]
  refine ⟨symGossipFin2_mem_doublyStochastic hp.le hq.le hpq, ?_⟩
  rw [symGossipFin2_spectralGapSq hpq]; nlinarith

private lemma symGossipFin2_posSemidef {p q : ℝ} (hpq : p + q = 1) (hqp : q ≤ p) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q).PosSemidef := by
  have hHerm : (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (symGossipFin2_isSymm p q)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Fin.isValue, ite_true, zero_ne_one, ite_false, one_ne_zero]
  have hid :
      v 0 * (p * v 0 + q * v 1) + v 1 * (q * v 0 + p * v 1) =
        ((p + q) / 2) * (v 0 + v 1) ^ 2 + ((p - q) / 2) * (v 0 - v 1) ^ 2 := by ring
  rw [hid, hpq]
  have hdiff : 0 ≤ (p - q) / 2 := by linarith
  positivity

private def liuMorseScalar (lam η : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (1 + η) * lam - η
  | n + 2 => (1 + η) * lam * liuMorseScalar lam η (n + 1) - η * liuMorseScalar lam η n

private lemma liuMorseMatrix_symGossipFin2_sub_completeConsensus {p q : ℝ} (hpq : p + q = 1)
    (η : ℝ) (t : ℕ) :
    Matrix.liuMorseMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q) η t -
        Matrix.completeConsensus (Fin 2) =
      (liuMorseScalar (p - q) η t) • Matrix.consensusProjMatrix (Fin 2) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then p else q
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.consensusProjMatrix (Fin 2)
  have hW : W = J + (p - q) • P := eq_add_of_sub_eq' (symGossipFin2_sub_completeConsensus hpq)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = J + P := by
    dsimp only [J, P]; rw [Matrix.consensusProjMatrix_eq_one_sub_completeConsensus]; abel
  have hmul : ∀ s : ℝ, W * (J + s • P) = J + ((p - q) * s) • P := fun s ↦ by
    rw [hW, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.completeConsensus_mul_self,
      Matrix.completeConsensus_mul_consensusProjMatrix,
      Matrix.consensusProjMatrix_mul_completeConsensus, Matrix.consensusProjMatrix_mul_self,
      smul_zero, smul_zero, add_zero, zero_add, smul_smul]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | n
    · change Matrix.liuMorseMatrix W η 0 - J = liuMorseScalar (p - q) η 0 • P
      rw [Matrix.liuMorseMatrix_zero, liuMorseScalar, one_smul, h1]; abel
    · change Matrix.liuMorseMatrix W η 1 - J = liuMorseScalar (p - q) η 1 • P
      rw [Matrix.liuMorseMatrix_one, liuMorseScalar, hW, h1]
      simp only [smul_add, smul_smul]; module
    · have hstep1 : Matrix.liuMorseMatrix W η (n + 1) =
          J + liuMorseScalar (p - q) η (n + 1) • P :=
        eq_add_of_sub_eq' (ih (n + 1) (by omega))
      have hstep0 : Matrix.liuMorseMatrix W η n = J + liuMorseScalar (p - q) η n • P :=
        eq_add_of_sub_eq' (ih n (by omega))
      change Matrix.liuMorseMatrix W η (n + 2) - J = liuMorseScalar (p - q) η (n + 2) • P
      rw [Matrix.liuMorseMatrix_add_two, hstep1, hstep0, hmul, liuMorseScalar]
      simp only [smul_add, smul_smul]; module

private lemma spectralGapSq_liuMorseMatrix_symGossipFin2 {p q : ℝ} (hpq : p + q = 1)
    (η : ℝ) (t : ℕ) :
    spectralGapSq
        (Matrix.liuMorseMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then p else q) η t) =
      (liuMorseScalar (p - q) η t) ^ 2 := by
  rw [spectralGapSq_def, liuMorseMatrix_symGossipFin2_sub_completeConsensus hpq, map_smul,
    norm_smul, Matrix.l2OpNorm_consensusProjMatrix, Real.norm_eq_abs, mul_one, sq_abs]

private lemma ceil_log_two_div_sqrt_eq {a : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 < a)
    (hlo : ((n - 1 : ℕ) : ℝ) ^ 2 * a < (0.6931471803 : ℝ) ^ 2)
    (hhi : (0.6931471808 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * a) :
    ⌈Real.log 2 / Real.sqrt a⌉₊ = n := by
  have hs_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hlog_lo := Real.log_two_gt_d9
  have hlog_hi := Real.log_two_lt_d9
  rw [Nat.ceil_eq_iff hn]
  constructor
  · rw [lt_div_iff₀ hs_pos]
    have hsq : (((n - 1 : ℕ) : ℝ) * Real.sqrt a) ^ 2 < (0.6931471803 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]; exact hlo
    nlinarith [mul_nonneg (Nat.cast_nonneg (n - 1) : (0 : ℝ) ≤ (n - 1 : ℕ)) hs_pos.le]
  · rw [div_le_iff₀ hs_pos]
    have hsq : (0.6931471808 : ℝ) ^ 2 ≤ ((n : ℝ) * Real.sqrt a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]; exact hhi
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hs_pos.le]

private lemma norm_sq_joint (z : JointSpace ℝ ℝ) :
    ‖z‖ ^ 2 = (WithLp.ofLp z).1 ^ 2 + (WithLp.ofLp z).2 ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 = _
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin2_joint (A : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) :
    ‖A‖ ^ 2 =
      (WithLp.ofLp (A 0)).1 ^ 2 + (WithLp.ofLp (A 0)).2 ^ 2 +
        (WithLp.ofLp (A 1)).1 ^ 2 + (WithLp.ofLp (A 1)).2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_sq_joint, norm_sq_joint]; ring

private lemma norm_sub_sq_fin2_joint (A B : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) :
    ‖A - B‖ ^ 2 =
      ((WithLp.ofLp (A 0)).1 - (WithLp.ofLp (B 0)).1) ^ 2 +
        ((WithLp.ofLp (A 0)).2 - (WithLp.ofLp (B 0)).2) ^ 2 +
        ((WithLp.ofLp (A 1)).1 - (WithLp.ofLp (B 1)).1) ^ 2 +
        ((WithLp.ofLp (A 1)).2 - (WithLp.ofLp (B 1)).2) ^ 2 := by
  rw [norm_sq_fin2_joint]
  simp only [PiLp.sub_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]

private lemma nodeAvg_fin2_joint_fst (A : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) :
    (WithLp.ofLp (nodeAvg A)).1 = ((WithLp.ofLp (A 0)).1 + (WithLp.ofLp (A 1)).1) / 2 := by
  rw [nodeAvg_def, Fin.sum_univ_two]
  simp only [Fintype.card_fin, Nat.cast_ofNat, WithLp.ofLp_smul, WithLp.ofLp_add,
    Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring

private lemma nodeAvg_fin2_joint_snd (A : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) :
    (WithLp.ofLp (nodeAvg A)).2 = ((WithLp.ofLp (A 0)).2 + (WithLp.ofLp (A 1)).2) / 2 := by
  rw [nodeAvg_def, Fin.sum_univ_two]
  simp only [Fintype.card_fin, Nat.cast_ofNat, WithLp.ofLp_smul, WithLp.ofLp_add,
    Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring

private lemma norm_sub_constVec_nodeAvg_sq_fin2_joint
    (A : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) :
    ‖A - constVec (nodeAvg A)‖ ^ 2 =
      (((WithLp.ofLp (A 0)).1 - (WithLp.ofLp (A 1)).1) ^ 2 +
        ((WithLp.ofLp (A 0)).2 - (WithLp.ofLp (A 1)).2) ^ 2) / 2 := by
  rw [norm_sub_sq_fin2_joint]
  simp only [constVec_apply, nodeAvg_fin2_joint_fst, nodeAvg_fin2_joint_snd]; ring

private lemma kronIdMap_fin2_joint_fst (W : Matrix (Fin 2) (Fin 2) ℝ)
    (X : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (Matrix.kronIdMap W X i)).1 =
      W i 0 * (WithLp.ofLp (X 0)).1 + W i 1 * (WithLp.ofLp (X 1)).1 := by
  rw [Matrix.kronIdMap_apply, Fin.sum_univ_two]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]

private lemma kronIdMap_fin2_joint_snd (W : Matrix (Fin 2) (Fin 2) ℝ)
    (X : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (Matrix.kronIdMap W X i)).2 =
      W i 0 * (WithLp.ofLp (X 0)).2 + W i 1 * (WithLp.ofLp (X 1)).2 := by
  rw [Matrix.kronIdMap_apply, Fin.sum_univ_two]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]

private lemma dogtZ_one_fin2_fst (W : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : Fin 2 → ℝ → ℝ → ℝ)
    (γ : ℝ) (z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (dogtZ W gx gy γ z0 1 i)).1 =
      W i 0 * ((WithLp.ofLp (z0 0)).1 -
          γ * gx 0 (WithLp.ofLp (z0 0)).1 (WithLp.ofLp (z0 0)).2) +
        W i 1 * ((WithLp.ofLp (z0 1)).1 -
          γ * gx 1 (WithLp.ofLp (z0 1)).1 (WithLp.ofLp (z0 1)).2) := by
  rw [dogtZ_succ, dogtZ_zero, dogtZPrev_zero, dogtR_zero, add_sub_cancel_right,
    kronIdMap_fin2_joint_fst]
  simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub,
    Prod.smul_fst, smul_eq_mul, stackedGrad_apply, saddleGrad_apply]

private lemma dogtZ_one_fin2_snd (W : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : Fin 2 → ℝ → ℝ → ℝ)
    (γ : ℝ) (z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (dogtZ W gx gy γ z0 1 i)).2 =
      W i 0 * ((WithLp.ofLp (z0 0)).2 +
          γ * gy 0 (WithLp.ofLp (z0 0)).1 (WithLp.ofLp (z0 0)).2) +
        W i 1 * ((WithLp.ofLp (z0 1)).2 +
          γ * gy 1 (WithLp.ofLp (z0 1)).1 (WithLp.ofLp (z0 1)).2) := by
  rw [dogtZ_succ, dogtZ_zero, dogtZPrev_zero, dogtR_zero, add_sub_cancel_right,
    kronIdMap_fin2_joint_snd]
  simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub,
    Prod.smul_snd, smul_eq_mul, stackedGrad_apply, saddleGrad_apply]
  ring

private lemma dogtR_one_fin2_fst (W : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : Fin 2 → ℝ → ℝ → ℝ)
    (γ : ℝ) (z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (dogtR W gx gy γ z0 1 i)).1 =
      W i 0 * gx 0 (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1
          (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 +
        W i 1 * gx 1 (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1
          (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 := by
  rw [dogtR_succ, dogtZ_zero, dogtR_zero, add_sub_cancel_left, kronIdMap_fin2_joint_fst]
  simp only [stackedGrad_apply, saddleGrad_apply]

private lemma dogtR_one_fin2_snd (W : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : Fin 2 → ℝ → ℝ → ℝ)
    (γ : ℝ) (z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (dogtR W gx gy γ z0 1 i)).2 =
      W i 0 * (-gy 0 (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1
          (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2) +
        W i 1 * (-gy 1 (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1
          (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2) := by
  rw [dogtR_succ, dogtZ_zero, dogtR_zero, add_sub_cancel_left, kronIdMap_fin2_joint_snd]
  simp only [stackedGrad_apply, saddleGrad_apply]

private lemma dogtZ_two_fin2_fst (W : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : Fin 2 → ℝ → ℝ → ℝ)
    (γ : ℝ) (z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (dogtZ W gx gy γ z0 2 i)).1 =
      W i 0 * ((WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1 -
          γ * ((WithLp.ofLp (dogtR W gx gy γ z0 1 0)).1 +
            gx 0 (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1
              (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 -
            gx 0 (WithLp.ofLp (z0 0)).1 (WithLp.ofLp (z0 0)).2)) +
        W i 1 * ((WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1 -
          γ * ((WithLp.ofLp (dogtR W gx gy γ z0 1 1)).1 +
            gx 1 (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1
              (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 -
            gx 1 (WithLp.ofLp (z0 1)).1 (WithLp.ofLp (z0 1)).2)) := by
  rw [dogtZ_succ, dogtZPrev_succ, dogtZ_zero, kronIdMap_fin2_joint_fst]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
    WithLp.ofLp_smul, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, stackedGrad_apply,
    saddleGrad_apply]

private lemma dogtZ_two_fin2_snd (W : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : Fin 2 → ℝ → ℝ → ℝ)
    (γ : ℝ) (z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ) (i : Fin 2) :
    (WithLp.ofLp (dogtZ W gx gy γ z0 2 i)).2 =
      W i 0 * ((WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 -
          γ * ((WithLp.ofLp (dogtR W gx gy γ z0 1 0)).2 -
            gy 0 (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1
              (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 +
            gy 0 (WithLp.ofLp (z0 0)).1 (WithLp.ofLp (z0 0)).2)) +
        W i 1 * ((WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 -
          γ * ((WithLp.ofLp (dogtR W gx gy γ z0 1 1)).2 -
            gy 1 (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1
              (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 +
            gy 1 (WithLp.ofLp (z0 1)).1 (WithLp.ofLp (z0 1)).2)) := by
  rw [dogtZ_succ, dogtZPrev_succ, dogtZ_zero, kronIdMap_fin2_joint_snd]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
    WithLp.ofLp_smul, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, stackedGrad_apply,
    saddleGrad_apply]
  ring

private lemma nearBipartite_hasConsensusGap :
    HasConsensusGap Matrix.nearBipartiteGossipFin2 := by
  rw [hasConsensusGap_iff]
  refine ⟨Matrix.nearBipartiteGossipFin2_mem_doublyStochastic, ?_⟩
  rw [spectralGapSq_def, Matrix.l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus]; norm_num

end PrivateHelpers

/-! ### 2. Surrogate Function Dual Regularization Sign -/

section SurrogateErratum

/-- On the `1`-strongly convex-concave, jointly `1`-smooth quadratic saddle objective
`(x, y) ↦ (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2` at `γ = 1 / 2` and zero base point, the literal
source surrogate `sourceSurrogateObj` is not concave in `y`, is unbounded above in `y`, and
admits no saddle point on `ℝ × ℝ`. -/
theorem erratum_surrogate_not_concave :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2
    let gx : ℝ → ℝ → ℝ := fun x _ ↦ x
    let gy : ℝ → ℝ → ℝ := fun _ y ↦ -y
    IsStronglyConvexConcave 1 f ∧
      HasJointLipschitzGrad 1 f gx gy ∧
      ¬ ConcaveOn ℝ Set.univ (fun y ↦ sourceSurrogateObj f gx gy (1 / 2) 0 0 0 0 0 y) ∧
      (∀ M : ℝ, ∃ y : ℝ, M < sourceSurrogateObj f gx gy (1 / 2) 0 0 0 0 0 y) ∧
      ¬ ∃ xStar yStar : ℝ,
          IsSaddlePointOn Set.univ Set.univ
            (sourceSurrogateObj f gx gy (1 / 2) 0 0 0 0) xStar yStar := by
  intro f gx gy
  have hS : ∀ x y : ℝ,
      sourceSurrogateObj f gx gy (1 / 2) 0 0 0 0 x y = (3 / 2) * x ^ 2 + (1 / 2) * y ^ 2 := by
    intro x y
    simp only [sourceSurrogateObj_apply, f, gx, gy, sub_zero, Real.norm_eq_abs, sq_abs,
      neg_zero, inner_zero_left, add_zero]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert isStronglyConvexConcave_quad 1 1 0 1 0 0 0
      (by norm_num) (by norm_num) (by norm_num) using 1
    funext x y; ring
  · convert hasJointLipschitzGrad_quad 1 1 0 1 0 0 0
      (by norm_num) (by norm_num) (by norm_num) using 1 <;> (funext x y; ring)
  · intro hconc
    have hineq := hconc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, hS] at hineq; norm_num at hineq
  · intro M
    refine ⟨|M| + 2, ?_⟩
    rw [hS]; nlinarith [le_abs_self M, abs_nonneg M]
  · rintro ⟨xStar, yStar, hsaddle⟩
    have hineq := hsaddle xStar (Set.mem_univ xStar) (|yStar| + 1) (Set.mem_univ _)
    rw [hS, hS] at hineq; nlinarith [abs_nonneg yStar, sq_abs yStar]

end SurrogateErratum

/-! ### 3. Joint Saddle-Gradient Lipschitz Constant -/

section SmoothnessErratum

/-- On the `(1 / 5)`-strongly convex-concave, jointly `1`-smooth quadratic objective
`(x, y) ↦ (3 / 10) * x ^ 2 + (4 / 5) * x * y - (1 / 10) * y ^ 2`, the stacked saddle gradient
strictly exceeds the squared Lipschitz bound with factor `1 ^ 2` (`5 < 149 / 25`). -/
theorem erratum_smoothness_joint_factor :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (3 / 10) * x ^ 2 + (4 / 5) * x * y - (1 / 10) * y ^ 2
    let gx : ℝ → ℝ → ℝ := fun x y ↦ (3 / 5) * x + (4 / 5) * y
    let gy : ℝ → ℝ → ℝ := fun x y ↦ (4 / 5) * x - (1 / 5) * y
    IsStronglyConvexConcave (1 / 5) f ∧
      HasJointLipschitzGrad 1 f gx gy ∧
      ∃ z z' : JointSpace ℝ ℝ,
        1 ^ 2 * ‖z - z'‖ ^ 2 < ‖saddleGrad gx gy z - saddleGrad gx gy z'‖ ^ 2 := by
  intro f gx gy
  refine ⟨?_, ?_, WithLp.toLp 2 ((2 : ℝ), (1 : ℝ)), 0, ?_⟩
  · convert isStronglyConvexConcave_quad (1 / 5) (3 / 5) (4 / 5) (1 / 5) 0 0 0
      (by norm_num) (by norm_num) (by norm_num) using 1
    funext x y; ring
  · convert hasJointLipschitzGrad_quad 1 (3 / 5) (4 / 5) (1 / 5) 0 0 0
      (by norm_num) (by norm_num) (by norm_num) using 1 <;> (funext x y; ring)
  · rw [norm_sq_joint, norm_sq_joint]
    simp only [sub_zero, saddleGrad_apply, gx, gy, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      WithLp.ofLp_zero, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
    norm_num

end SmoothnessErratum

/-! ### 4. Iterate Gap Bound and `‖W - I‖₂²` Operator Norm -/

section IterateGapErratum

/-- Although `Matrix.nearBipartiteGossipFin2` satisfies `HasConsensusGap`, the squared Euclidean
operator norm of `W - 1` strictly exceeds `2` (`(1.98) ^ 2 = 3.9204 > 2`). -/
theorem erratum_lem_z_iter_gap_opnorm_gt_two :
    HasConsensusGap Matrix.nearBipartiteGossipFin2 ∧
      2 < ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (Matrix.nearBipartiteGossipFin2 - 1)‖ ^ 2 := by
  refine ⟨nearBipartite_hasConsensusGap, ?_⟩
  let v := Matrix.disagreementVecFin2
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.nearBipartiteGossipFin2 - 1)
  have hclm :
      T v = WithLp.toLp 2 (Matrix.mulVec (Matrix.nearBipartiteGossipFin2 - 1) v.ofLp) := by
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    rw [Matrix.ofLp_toEuclideanCLM]
  have hlt := Matrix.sqrt_two_mul_lt_norm_nearBipartiteGossipFin2_sub_one
  have hle : ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
  rw [hclm] at hle
  have hv_pos : 0 < ‖v‖ := by
    rw [Matrix.kronIdMap_completeConsensus_disagreementVecFin2.2]
    exact Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt : Real.sqrt 2 < ‖T‖ := by nlinarith
  have hsq : Real.sqrt 2 ^ 2 < ‖T‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2, norm_nonneg T]
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

/-- On `Matrix.nearBipartiteGossipFin2` with `1`-strongly convex-concave, jointly `1`-smooth local
objectives and stepsize `γ = 1 / 10`, the un-repaired iterate-gap upper bound at `k = 0` equals
`229 / 25`, strictly below `‖Z_1 - Z_0‖ ^ 2 = 7921 / 800`. -/
theorem erratum_lem_z_iter_gap :
    let W := Matrix.nearBipartiteGossipFin2
    let γ : ℝ := 1 / 10
    let f : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (1 / 2) * (x - 7 / 2) ^ 2 - (1 / 2) * y ^ 2
      else (1 / 2) * (x + 7 / 2) ^ 2 - (1 / 2) * y ^ 2
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun i x _ ↦ if i = 0 then x - 7 / 2 else x + 7 / 2
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun _ _ y ↦ -y
    let z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ :=
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
        else WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ))
    HasConsensusGap W ∧
      (∀ i, IsStronglyConvexConcave 1 (f i)) ∧
      (∀ i, HasJointLipschitzGrad 1 (f i) (gx i) (gy i)) ∧
      4 * γ ^ 2 * 1 ^ 2 * ‖dogtZ W gx gy γ z0 0 - dogtZPrev W gx gy γ z0 0‖ ^ 2 +
          (4 + 8 * γ ^ 2 * 1 ^ 2) *
            ‖dogtZ W gx gy γ z0 0 - constVec (nodeAvg (dogtZ W gx gy γ z0 0))‖ ^ 2 +
          8 * γ ^ 2 *
            ‖dogtR W gx gy γ z0 0 - constVec (nodeAvg (dogtR W gx gy γ z0 0))‖ ^ 2 +
          8 * (Fintype.card (Fin 2) : ℝ) * γ ^ 2 *
            ‖avgSaddleGrad gx gy (nodeAvg (dogtZ W gx gy γ z0 0))‖ ^ 2 <
        ‖dogtZ W gx gy γ z0 1 - dogtZ W gx gy γ z0 0‖ ^ 2 := by
  intro W γ f gx gy z0
  refine ⟨nearBipartite_hasConsensusGap, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · convert isStronglyConvexConcave_quad 1 1 0 1 (-(7 / 2)) 0 (49 / 8)
        (by norm_num) (by norm_num) (by norm_num) using 1
      funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
    · convert isStronglyConvexConcave_quad 1 1 0 1 (7 / 2) 0 (49 / 8)
        (by norm_num) (by norm_num) (by norm_num) using 1
      funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
  · intro i; fin_cases i
    · convert hasJointLipschitzGrad_quad 1 1 0 1 (-(7 / 2)) 0 (49 / 8)
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gy]; ring
    · convert hasJointLipschitzGrad_quad 1 1 0 1 (7 / 2) 0 (49 / 8)
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gy]; ring
  · have hz10_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1 = -(49 / 40) := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz10_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 = 0 := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]
    have hz11_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1 = 49 / 40 := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz11_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 = 0 := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]
    have hcons0 : ‖z0 - constVec (nodeAvg z0)‖ ^ 2 = 2 := by
      rw [norm_sub_constVec_nodeAvg_sq_fin2_joint]; simp [z0]; norm_num
    have htrack0 :
        ‖dogtR W gx gy γ z0 0 - constVec (nodeAvg (dogtR W gx gy γ z0 0))‖ ^ 2 = 25 / 2 := by
      rw [dogtR_zero, norm_sub_constVec_nodeAvg_sq_fin2_joint]
      simp [z0, gx, gy, stackedGrad_apply, saddleGrad_apply]; norm_num
    have havg0 : ‖avgSaddleGrad gx gy (nodeAvg z0)‖ ^ 2 = 0 := by
      rw [avgSaddleGrad_apply, saddleGrad_apply, norm_sq_joint,
        nodeAvg_fin2_joint_fst, nodeAvg_fin2_joint_snd]
      simp [avgGradX_apply, avgGradY_apply, Fin.sum_univ_two, z0, gx, gy]
    have hgap1 : ‖dogtZ W gx gy γ z0 1 - z0‖ ^ 2 = 7921 / 800 := by
      rw [norm_sub_sq_fin2_joint, hz10_1, hz10_2, hz11_1, hz11_2]; simp [z0]; norm_num
    rw [dogtZ_zero, dogtZPrev_zero, sub_self, norm_zero, hcons0, htrack0, havg0, hgap1]
    simp only [Fintype.card_fin, Nat.cast_ofNat, γ]; norm_num

end IterateGapErratum

/-! ### 5. Consensus Error Contraction -/

section ConsensusErratum

/-- On the symmetric PSD doubly stochastic matrix `W = [[3/4, 1/4], [1/4, 3/4]]` with
`(1 / 100)`-strongly convex-concave, jointly `1`-smooth local objectives and stepsize
`γ = 1 / 100 ≤ 1 / (4 * 1)`, the un-repaired consensus error inequality fails strictly at
`k = 1`. -/
theorem erratum_lem_cons :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
    let γ : ℝ := 1 / 100
    let f : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (3 / 10) * x ^ 2 + (4 / 5) * x * y - (1 / 200) * y ^ 2 - 99 * x + 101 * y
      else (1 / 200) * x ^ 2 - (4 / 5) * x * y - (3 / 10) * y ^ 2 - 101 * x + 99 * y
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (3 / 5) * x + (4 / 5) * y - 99
      else (1 / 100) * x - (4 / 5) * y - 101
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (4 / 5) * x - (1 / 100) * y + 101
      else -(4 / 5) * x - (3 / 5) * y + 99
    let z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ :=
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then WithLp.toLp 2 ((-1 / 50 : ℝ), (1 / 50 : ℝ))
        else WithLp.toLp 2 ((1 / 50 : ℝ), (-1 / 50 : ℝ))
    HasConsensusGap W ∧
      W.IsSymm ∧
      W.PosSemidef ∧
      (∀ i, IsStronglyConvexConcave (1 / 100) (f i)) ∧
      (∀ i, HasJointLipschitzGrad 1 (f i) (gx i) (gy i)) ∧
      γ ≤ 1 / (4 * 1) ∧
      (1 + spectralGapSq W) / 2 *
            ‖dogtZ W gx gy γ z0 1 - constVec (nodeAvg (dogtZ W gx gy γ z0 1))‖ ^ 2 +
          2 * γ ^ 2 * (1 + spectralGapSq W) * spectralGapSq W / (1 - spectralGapSq W) *
            ‖dogtR W gx gy γ z0 1 - constVec (nodeAvg (dogtR W gx gy γ z0 1))‖ ^ 2 +
          2 * γ ^ 2 * (1 + spectralGapSq W) * spectralGapSq W * 1 ^ 2 / (1 - spectralGapSq W) *
            ‖dogtZ W gx gy γ z0 1 - dogtZPrev W gx gy γ z0 1‖ ^ 2 <
        ‖dogtZ W gx gy γ z0 2 - constVec (nodeAvg (dogtZ W gx gy γ z0 2))‖ ^ 2 := by
  intro W γ f gx gy z0
  have hρ : spectralGapSq W = 1 / 4 := by
    rw [show W = Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4 from rfl,
      symGossipFin2_spectralGapSq (by norm_num)]
    norm_num
  refine ⟨symGossipFin2_hasConsensusGap (by norm_num) (by norm_num) (by norm_num),
    symGossipFin2_isSymm (3 / 4) (1 / 4),
    symGossipFin2_posSemidef (by norm_num) (by norm_num), ?_, ?_, by norm_num [γ], ?_⟩
  · intro i; fin_cases i
    · convert isStronglyConvexConcave_quad (1 / 100) (3 / 5) (4 / 5) (1 / 100) (-99) 101 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
    · convert isStronglyConvexConcave_quad (1 / 100) (1 / 100) (-(4 / 5)) (3 / 5) (-101) 99 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
  · intro i; fin_cases i
    · convert hasJointLipschitzGrad_quad 1 (3 / 5) (4 / 5) (1 / 100) (-99) 101 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gy, Fin.zero_eta, ↓reduceIte]
    · convert hasJointLipschitzGrad_quad 1 (1 / 100) (-(4 / 5)) (3 / 5) (-101) 99 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gy, Fin.mk_one, one_ne_zero, ↓reduceIte]
  · have hz10_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1 = 1969859 / 2000000 := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz10_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 = 2029737 / 2000000 := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]; norm_num
    have hz11_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1 = 2029737 / 2000000 := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz11_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 = 1969859 / 2000000 := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]; norm_num
    have hr10_1 : (WithLp.ofLp (dogtR W gx gy γ z0 1 0)).1 = -(78913847483 / 800000000) := by
      rw [dogtR_one_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gx]; norm_num
    have hr10_2 : (WithLp.ofLp (dogtR W gx gy γ z0 1 0)).2 = -(80586106449 / 800000000) := by
      rw [dogtR_one_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gy]; norm_num
    have hr11_1 : (WithLp.ofLp (dogtR W gx gy γ z0 1 1)).1 = -(80586106449 / 800000000) := by
      rw [dogtR_one_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gx]; norm_num
    have hr11_2 : (WithLp.ofLp (dogtR W gx gy γ z0 1 1)).2 = -(78913847483 / 800000000) := by
      rw [dogtR_one_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gy]; norm_num
    have hz20_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 2 0)).1 = 63217815883 / 32000000000 := by
      rw [dogtZ_two_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2, hr10_1, hr11_1]
      simp [W, γ, z0, gx]; norm_num
    have hz20_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 2 0)).2 = 321910736313 / 160000000000 := by
      rw [dogtZ_two_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2, hr10_2, hr11_2]
      simp [W, γ, z0, gy]; norm_num
    have hz21_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 2 1)).1 = 321910736313 / 160000000000 := by
      rw [dogtZ_two_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2, hr10_1, hr11_1]
      simp [W, γ, z0, gx]; norm_num
    have hz21_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 2 1)).2 = 63217815883 / 32000000000 := by
      rw [dogtZ_two_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2, hr10_2, hr11_2]
      simp [W, γ, z0, gy]; norm_num
    rw [hρ, norm_sub_constVec_nodeAvg_sq_fin2_joint, norm_sub_constVec_nodeAvg_sq_fin2_joint,
      norm_sub_constVec_nodeAvg_sq_fin2_joint, dogtZPrev_succ, norm_sub_sq_fin2_joint, dogtZ_zero,
      hz10_1, hz10_2, hz11_1, hz11_2, hr10_1, hr10_2, hr11_1, hr11_2,
      hz20_1, hz20_2, hz21_1, hz21_2]
    simp only [z0, γ, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num

end ConsensusErratum

/-! ### 6. Gradient Tracking Contraction -/

section TrackingErratum

/-- On `Matrix.nearBipartiteGossipFin2` with jointly `1`-smooth local objectives and stepsize
`γ = 1 / 100000` satisfying both tracking stepsize bounds, the un-repaired gradient-tracking
contraction inequality fails strictly at `k = 0`. -/
theorem erratum_lem_track :
    let W := Matrix.nearBipartiteGossipFin2
    let γ : ℝ := 1 / 100000
    let f : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (7 / 20) * (x + y) ^ 2 - 91 * x - 91 * y
      else (7 / 20) * (x + y) ^ 2 + 91 * x + 91 * y
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (7 / 10) * (x + y) - 91 else (7 / 10) * (x + y) + 91
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (7 / 10) * (x + y) - 91 else (7 / 10) * (x + y) + 91
    let z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ :=
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
        else WithLp.toLp 2 ((-1 : ℝ), (-1 : ℝ))
    HasConsensusGap W ∧
      (∀ i, HasJointLipschitzGrad 1 (f i) (gx i) (gy i)) ∧
      γ ≤ 1 / (4 * 1) ∧
      γ ≤ (1 - spectralGapSq W) / (8 * 1 * Real.sqrt (spectralGapSq W)) ∧
      (3 + spectralGapSq W) / 4 *
            ‖dogtR W gx gy γ z0 0 - constVec (nodeAvg (dogtR W gx gy γ z0 0))‖ ^ 2 +
          8 * γ ^ 2 * 1 ^ 4 * spectralGapSq W / (1 - spectralGapSq W) *
            ‖dogtZ W gx gy γ z0 0 - dogtZPrev W gx gy γ z0 0‖ ^ 2 +
          9 * 1 ^ 2 * spectralGapSq W / (1 - spectralGapSq W) *
            ‖dogtZ W gx gy γ z0 0 - constVec (nodeAvg (dogtZ W gx gy γ z0 0))‖ ^ 2 +
          16 * (Fintype.card (Fin 2) : ℝ) * γ ^ 2 * 1 ^ 2 * spectralGapSq W /
              (1 - spectralGapSq W) *
            ‖avgSaddleGrad gx gy (nodeAvg (dogtZ W gx gy γ z0 0))‖ ^ 2 <
        ‖dogtR W gx gy γ z0 1 - constVec (nodeAvg (dogtR W gx gy γ z0 1))‖ ^ 2 := by
  intro W γ f gx gy z0
  have hρ : spectralGapSq W = (49 / 50 : ℝ) ^ 2 := by
    rw [spectralGapSq_def, Matrix.l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus]; norm_num
  have hsqrtρ : Real.sqrt (spectralGapSq W) = 49 / 50 := by
    rw [hρ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 50)]
  refine ⟨nearBipartite_hasConsensusGap, ?_, by norm_num [γ], ?_, ?_⟩
  · intro i; fin_cases i
    · convert hasJointLipschitzGrad_quad 1 (7 / 10) (7 / 10) (-(7 / 10)) (-91) (-91) 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gy, Fin.zero_eta, ↓reduceIte]; ring
    · convert hasJointLipschitzGrad_quad 1 (7 / 10) (7 / 10) (-(7 / 10)) 91 91 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gy, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
  · rw [hsqrtρ, hρ]; norm_num [γ]
  · have hz10_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1 = -(766311 / 781250) := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz10_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 = -(764939 / 781250) := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]; norm_num
    have hz11_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1 = 766311 / 781250 := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz11_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 = 764939 / 781250 := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]; norm_num
    have hr10_1 : (WithLp.ofLp (dogtR W gx gy γ z0 1 0)).1 = 1131557 / 12500 := by
      rw [dogtR_one_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gx]; norm_num
    have hr10_2 : (WithLp.ofLp (dogtR W gx gy γ z0 1 0)).2 = -(1131557 / 12500) := by
      rw [dogtR_one_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gy]; norm_num
    have hr11_1 : (WithLp.ofLp (dogtR W gx gy γ z0 1 1)).1 = -(1131557 / 12500) := by
      rw [dogtR_one_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gx]; norm_num
    have hr11_2 : (WithLp.ofLp (dogtR W gx gy γ z0 1 1)).2 = 1131557 / 12500 := by
      rw [dogtR_one_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gy]; norm_num
    have havg0 : ‖avgSaddleGrad gx gy (nodeAvg z0)‖ ^ 2 = 0 := by
      rw [avgSaddleGrad_apply, saddleGrad_apply, norm_sq_joint,
        nodeAvg_fin2_joint_fst, nodeAvg_fin2_joint_snd]
      simp [avgGradX_apply, avgGradY_apply, Fin.sum_univ_two, z0, gx, gy]
    rw [dogtZ_zero, dogtZPrev_zero, havg0, sub_self, norm_zero, hρ,
      norm_sub_constVec_nodeAvg_sq_fin2_joint, norm_sub_constVec_nodeAvg_sq_fin2_joint,
      norm_sub_constVec_nodeAvg_sq_fin2_joint, dogtR_zero,
      hr10_1, hr10_2, hr11_1, hr11_2]
    simp [z0, γ, gx, gy, stackedGrad_apply, saddleGrad_apply]; norm_num

end TrackingErratum

/-! ### 7. Optimality Gap Inequality and Saddle Lower Bound -/

section OptimalityGapErratum

/-- On the symmetric PSD doubly stochastic matrix `W = [[3/5, 2/5], [2/5, 3/5]]`
(`spectralGapSq W = 1 / 25 > 0`) with heterogeneous `1`-strongly convex-concave, jointly
`1`-smooth local objectives whose average has saddle point `zStar = 0`, at `γ = 1 / 8` satisfying
the literal stepsize bound and `z0 = 0`, the un-repaired optimality gap upper bound at `k = 0`
equals `-13 / 4096 < 0 = ‖xiGap W gx gy γ z0 0 1‖ ^ 2`. -/
theorem erratum_lem_opt :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 5 : ℝ) else 2 / 5
    let γ : ℝ := 1 / 8
    let f : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2 + x
      else (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2 - x
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun i x _ ↦ if i = 0 then x + 1 else x - 1
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun _ _ y ↦ -y
    let z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ := 0
    HasConsensusGap W ∧
      W.IsSymm ∧
      W.PosSemidef ∧
      0 < spectralGapSq W ∧
      (∀ i, IsStronglyConvexConcave 1 (f i)) ∧
      (∀ i, HasJointLipschitzGrad 1 (f i) (gx i) (gy i)) ∧
      IsSaddlePointOn Set.univ Set.univ (avgObj f)
        (WithLp.ofLp (0 : JointSpace ℝ ℝ)).1 (WithLp.ofLp (0 : JointSpace ℝ ℝ)).2 ∧
      γ ≤ min (1 / (8 * 1)) ((1 - spectralGapSq W) / (8 * 1 * spectralGapSq W)) ∧
      (1 - 3 * γ * 1 / 4) * ‖xiGap W gx gy γ z0 0 0‖ ^ 2 +
          5 * γ ^ 2 * 1 ^ 2 / (4 * (Fintype.card (Fin 2) : ℝ)) *
            ‖dogtZ W gx gy γ z0 0 - dogtZPrev W gx gy γ z0 0‖ ^ 2 +
          4 * γ * 1 / (Fintype.card (Fin 2) : ℝ) *
            ‖dogtZ W gx gy γ z0 0 - constVec (nodeAvg (dogtZ W gx gy γ z0 0))‖ ^ 2 +
          9 * γ ^ 3 * 1 * spectralGapSq W /
              ((Fintype.card (Fin 2) : ℝ) * (1 - spectralGapSq W)) *
            ‖dogtR W gx gy γ z0 0 - constVec (nodeAvg (dogtR W gx gy γ z0 0))‖ ^ 2 -
          γ ^ 2 / (4 * (Fintype.card (Fin 2) : ℝ)) *
            ‖stackedGrad gx gy (constVec (nodeAvg (dogtZ W gx gy γ z0 0)))‖ ^ 2 <
        ‖xiGap W gx gy γ z0 0 1‖ ^ 2 := by
  intro W γ f gx gy z0
  have hW_gap : HasConsensusGap W :=
    symGossipFin2_hasConsensusGap (by norm_num) (by norm_num) (by norm_num)
  have hρ : spectralGapSq W = 1 / 25 := by
    rw [show W = Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 5 : ℝ) else 2 / 5 from rfl,
      symGossipFin2_spectralGapSq (by norm_num)]
    norm_num
  have hconv : ∀ i, IsStronglyConvexConcave 1 (f i) := fun i ↦ by
    fin_cases i
    · convert isStronglyConvexConcave_quad 1 1 0 1 1 0 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
    · convert isStronglyConvexConcave_quad 1 1 0 1 (-1) 0 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
  have hsmooth : ∀ i, HasJointLipschitzGrad 1 (f i) (gx i) (gy i) := fun i ↦ by
    fin_cases i
    · convert hasJointLipschitzGrad_quad 1 1 0 1 1 0 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gy]; ring
    · convert hasJointLipschitzGrad_quad 1 1 0 1 (-1) 0 0
        (by norm_num) (by norm_num) (by norm_num) using 1
      · funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gy]; ring
  have hsaddle :
      IsSaddlePointOn Set.univ Set.univ (avgObj f)
        (WithLp.ofLp (0 : JointSpace ℝ ℝ)).1 (WithLp.ofLp (0 : JointSpace ℝ ℝ)).2 := by
    rw [isSaddlePointOn_iff_saddleGrad_eq_zero (isStronglyConvexConcave_avgObj hconv)
      (hasJointLipschitzGrad_avgObj hsmooth)]
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    apply Prod.ext <;>
      simp [saddleGrad_apply, avgGradX_apply, avgGradY_apply, Fin.sum_univ_two, gx, gy]
  refine ⟨hW_gap, symGossipFin2_isSymm (3 / 5) (2 / 5),
    symGossipFin2_posSemidef (by norm_num) (by norm_num), by rw [hρ]; norm_num, hconv, hsmooth,
    hsaddle, by rw [hρ]; simp only [le_min_iff, γ]; norm_num, ?_⟩
  have htrack0 :
      ‖dogtR W gx gy γ z0 0 - constVec (nodeAvg (dogtR W gx gy γ z0 0))‖ ^ 2 = 2 := by
    rw [dogtR_zero, norm_sub_constVec_nodeAvg_sq_fin2_joint]
    simp [z0, gx, gy, stackedGrad_apply, saddleGrad_apply]; norm_num
  have hstack0 : ‖stackedGrad gx gy (constVec (nodeAvg z0))‖ ^ 2 = 2 := by
    rw [show z0 = 0 from rfl, nodeAvg_zero, constVec_zero, norm_sq_fin2_joint]
    simp [gx, gy, stackedGrad_apply, saddleGrad_apply]; norm_num
  have hxi1 : ‖xiGap W gx gy γ z0 0 1‖ ^ 2 = 0 := by
    have hz10_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1 = -(1 / 40) := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz10_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 = 0 := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]
    have hz11_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1 = 1 / 40 := by
      rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx]; norm_num
    have hz11_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 = 0 := by
      rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy]
    have hg1 : nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 1)) = 0 := by
      apply (WithLp.ofLp_injective 2).eq_iff.mp; apply Prod.ext
      · rw [nodeAvg_fin2_joint_fst]
        simp only [stackedGrad_apply, saddleGrad_apply, WithLp.ofLp_toLp, hz10_1, hz11_1]
        simp [gx]
      · rw [nodeAvg_fin2_joint_snd]
        simp only [stackedGrad_apply, saddleGrad_apply, WithLp.ofLp_toLp, hz10_2, hz11_2]
        simp [gy]
    rw [xiGap_succ hW_gap.isBalancedConsensus 0 0, xiGap_zero, show z0 = 0 from rfl,
      nodeAvg_zero, sub_zero, hg1, smul_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
  rw [hρ, dogtZ_zero, dogtZPrev_zero, htrack0, hstack0, hxi1, xiGap_zero, show z0 = 0 from rfl]
  simp only [nodeAvg_zero, constVec_zero, sub_self, norm_zero, Fintype.card_fin,
    Nat.cast_ofNat, γ]
  norm_num

/-- On the `1`-strongly convex-concave saddle objective
`(x, y) ↦ (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2` with saddle point `(0, 0)`, moving in the dual
coordinate to `(0, 1)` gives
`f 0 1 - f 0 0 = -(1 / 2) < 1 / 2 = (1 / 2) * ‖(0, 1) - (0, 0)‖ ^ 2`, refuting a
minimization-type quadratic lower bound `f(z) - f(z*) ≥ (μ / 2) ‖z - z*‖ ^ 2`. -/
theorem erratum_lem_opt_saddle_lower_bound :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2
    IsStronglyConvexConcave 1 f ∧
      IsSaddlePointOn Set.univ Set.univ f 0 0 ∧
      f 0 1 - f 0 0 = -(1 / 2) ∧
      (1 / 2) * ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) - (0 : JointSpace ℝ ℝ)‖ ^ 2 = 1 / 2 ∧
      f 0 1 - f 0 0 <
        (1 / 2) * ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) - (0 : JointSpace ℝ ℝ)‖ ^ 2 := by
  intro f
  have hconv : IsStronglyConvexConcave 1 f := by
    convert isStronglyConvexConcave_quad 1 1 0 1 0 0 0
      (by norm_num) (by norm_num) (by norm_num) using 1
    funext x y; ring
  have hsaddle : IsSaddlePointOn Set.univ Set.univ f 0 0 := fun x _ y _ ↦ by
    simp only [f]; nlinarith [sq_nonneg x, sq_nonneg y]
  have hval : f 0 1 - f 0 0 = -(1 / 2) := by simp only [f]; norm_num
  have hnorm :
      (1 / 2) * ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) - (0 : JointSpace ℝ ℝ)‖ ^ 2 = 1 / 2 := by
    rw [sub_zero, norm_sq_joint]; norm_num
  refine ⟨hconv, hsaddle, hval, hnorm, ?_⟩
  rw [hval, hnorm]; norm_num

end OptimalityGapErratum

/-! ### 8. Un-Repaired DOGT Lyapunov Functional -/

section TheoremOneErratum

/-- First Lyapunov coefficient `72 * γ * L / (n * (1 - ρ_W))` from the un-repaired DOGT
convergence analysis. -/
@[expose] noncomputable def sourceLyapC1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (L γ : ℝ) : ℝ :=
  72 * γ * L / ((Fintype.card ι : ℝ) * (1 - spectralGapSq W))

/-- Definitional expansion of `sourceLyapC1`. -/
theorem sourceLyapC1_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (L γ : ℝ) :
    sourceLyapC1 W L γ = 72 * γ * L / ((Fintype.card ι : ℝ) * (1 - spectralGapSq W)) := rfl

/-- Second Lyapunov coefficient `4608 * γ ^ 3 * L / (n * (1 - ρ_W) ^ 3)` from the un-repaired
DOGT convergence analysis. -/
@[expose] noncomputable def sourceLyapC2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (L γ : ℝ) : ℝ :=
  4608 * γ ^ 3 * L / ((Fintype.card ι : ℝ) * (1 - spectralGapSq W) ^ 3)

/-- Definitional expansion of `sourceLyapC2`. -/
theorem sourceLyapC2_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (L γ : ℝ) :
    sourceLyapC2 W L γ =
      4608 * γ ^ 3 * L / ((Fintype.card ι : ℝ) * (1 - spectralGapSq W) ^ 3) := rfl

/-- Un-repaired DOGT Lyapunov functional evaluated at iteration `k`. -/
@[expose] noncomputable def sourceDogtLyapunov {ι E₁ E₂ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (W : Matrix ι ι ℝ) (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (L γ : ℝ) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (zStar : JointSpace E₁ E₂)
    (k : ℕ) : ℝ :=
  ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
    (γ * L / (Fintype.card ι : ℝ)) *
      ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 +
    sourceLyapC1 W L γ *
      ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
    sourceLyapC2 W L γ *
      ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2

/-- Definitional expansion of `sourceDogtLyapunov`. -/
theorem sourceDogtLyapunov_def {ι E₁ E₂ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (W : Matrix ι ι ℝ) (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (L γ : ℝ) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (zStar : JointSpace E₁ E₂)
    (k : ℕ) :
    sourceDogtLyapunov W gx gy L γ z0 zStar k =
      ‖xiGap W gx gy γ z0 zStar k‖ ^ 2 +
        (γ * L / (Fintype.card ι : ℝ)) *
          ‖dogtZ W gx gy γ z0 k - dogtZPrev W gx gy γ z0 k‖ ^ 2 +
        sourceLyapC1 W L γ *
          ‖dogtZ W gx gy γ z0 k - constVec (nodeAvg (dogtZ W gx gy γ z0 k))‖ ^ 2 +
        sourceLyapC2 W L γ *
          ‖dogtR W gx gy γ z0 k - constVec (nodeAvg (dogtR W gx gy γ z0 k))‖ ^ 2 := rfl

/-- On the symmetric PSD doubly stochastic matrix `W = [[3/4, 1/4], [1/4, 3/4]]` with
`(1 / 10000)`-strongly convex-concave, jointly `1`-smooth local objectives whose average has
unique saddle point `0` and stepsize `γ = 1 / 128` satisfying the source stepsize bound, the
un-repaired Lyapunov functional strictly increases from `k = 0` to `k = 1`, violating geometric
contraction. -/
theorem erratum_thm_dogt :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
    let μ : ℝ := 1 / 10000
    let L : ℝ := 1
    let b : ℝ := 4 / 5
    let γ : ℝ := 1 / 128
    let f : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (μ / 2) * x ^ 2 - (μ / 2) * y ^ 2 + b * x * y - (b * 100) * y
      else (μ / 2) * x ^ 2 - (μ / 2) * y ^ 2 - b * x * y + (b * 100) * y
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then μ * x + b * y else μ * x - b * y
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then b * x - μ * y - b * 100 else -b * x - μ * y + b * 100
    let z0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace ℝ ℝ :=
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then WithLp.toLp 2 ((100 : ℝ), (-1 : ℝ))
        else WithLp.toLp 2 ((100 : ℝ), (1 : ℝ))
    HasConsensusGap W ∧
      W.IsSymm ∧
      W.PosSemidef ∧
      (∀ i, IsStronglyConvexConcave μ (f i)) ∧
      (∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i)) ∧
      IsSaddlePointOn Set.univ Set.univ (avgObj f)
        (WithLp.ofLp (0 : JointSpace ℝ ℝ)).1 (WithLp.ofLp (0 : JointSpace ℝ ℝ)).2 ∧
      γ ≤ min (1 / (64 * L))
        ((1 - spectralGapSq W) ^ 2 / (144 * L * Real.sqrt (spectralGapSq W))) ∧
      sourceDogtLyapunov W gx gy L γ z0 0 0 < sourceDogtLyapunov W gx gy L γ z0 0 1 ∧
      (1 - min (3 * γ * μ / 4) ((1 - spectralGapSq W) / 8)) ^ 1 *
          sourceDogtLyapunov W gx gy L γ z0 0 0 <
        sourceDogtLyapunov W gx gy L γ z0 0 1 := by
  intro W μ L b γ f gx gy z0
  have hW_gap : HasConsensusGap W :=
    symGossipFin2_hasConsensusGap (by norm_num) (by norm_num) (by norm_num)
  have hρ : spectralGapSq W = 1 / 4 := by
    rw [show W = Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4 from rfl,
      symGossipFin2_spectralGapSq (by norm_num)]
    norm_num
  have hsqrtρ : Real.sqrt (spectralGapSq W) = 1 / 2 := by
    rw [hρ, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconv : ∀ i, IsStronglyConvexConcave μ (f i) := fun i ↦ by
    fin_cases i
    · convert isStronglyConvexConcave_quad μ μ b μ 0 (-(b * 100)) 0
        (by norm_num [μ]) le_rfl le_rfl using 1
      funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
    · convert isStronglyConvexConcave_quad μ μ (-b) μ 0 (b * 100) 0
        (by norm_num [μ]) le_rfl le_rfl using 1
      funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
  have hsmooth : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i) := fun i ↦ by
    fin_cases i
    · convert hasJointLipschitzGrad_quad L μ b μ 0 (-(b * 100)) 0
        (by norm_num [L]) (by norm_num [μ, b, L]) (by norm_num [μ, b, L]) using 1
      · funext x y; simp only [f, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.zero_eta, ↓reduceIte]; ring
      · funext x y; simp only [gy, Fin.zero_eta, ↓reduceIte]; ring
    · convert hasJointLipschitzGrad_quad L μ (-b) μ 0 (b * 100) 0
        (by norm_num [L]) (by norm_num [μ, b, L]) (by norm_num [μ, b, L]) using 1
      · funext x y; simp only [f, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gx, Fin.mk_one, one_ne_zero, ↓reduceIte]; ring
      · funext x y; simp only [gy, Fin.mk_one, one_ne_zero, ↓reduceIte]
  have hsaddle :
      IsSaddlePointOn Set.univ Set.univ (avgObj f)
        (WithLp.ofLp (0 : JointSpace ℝ ℝ)).1 (WithLp.ofLp (0 : JointSpace ℝ ℝ)).2 := by
    rw [isSaddlePointOn_iff_saddleGrad_eq_zero (isStronglyConvexConcave_avgObj hconv)
      (hasJointLipschitzGrad_avgObj hsmooth)]
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    apply Prod.ext <;>
      simp [saddleGrad_apply, avgGradX_apply, avgGradY_apply, Fin.sum_univ_two, gx, gy]
  have hz10_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).1 = 1280079 / 12800 := by
    rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx, μ, b]; norm_num
  have hz10_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 0)).2 = -(1279999 / 2560000) := by
    rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy, μ, b]; norm_num
  have hz11_1 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).1 = 1280079 / 12800 := by
    rw [dogtZ_one_fin2_fst]; simp [W, γ, z0, gx, μ, b]; norm_num
  have hz11_2 : (WithLp.ofLp (dogtZ W gx gy γ z0 1 1)).2 = 1279999 / 2560000 := by
    rw [dogtZ_one_fin2_snd]; simp [W, γ, z0, gy, μ, b]; norm_num
  have hr10_1 : (WithLp.ofLp (dogtR W gx gy γ z0 1 0)).1 = -(49919881 / 128000000) := by
    rw [dogtR_one_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gx, μ, b]; norm_num
  have hr10_2 : (WithLp.ofLp (dogtR W gx gy γ z0 1 0)).2 = -(127679999 / 51200000000) := by
    rw [dogtR_one_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gy, μ, b]; norm_num
  have hr11_1 : (WithLp.ofLp (dogtR W gx gy γ z0 1 1)).1 = -(49919881 / 128000000) := by
    rw [dogtR_one_fin2_fst, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gx, μ, b]; norm_num
  have hr11_2 : (WithLp.ofLp (dogtR W gx gy γ z0 1 1)).2 = 127679999 / 51200000000 := by
    rw [dogtR_one_fin2_snd, hz10_1, hz10_2, hz11_1, hz11_2]; simp [W, gy, μ, b]; norm_num
  have hxi0 : ‖xiGap W gx gy γ z0 0 0‖ ^ 2 = 10000 := by
    rw [xiGap_zero, sub_zero, norm_sq_joint, nodeAvg_fin2_joint_fst, nodeAvg_fin2_joint_snd]
    simp [z0]; norm_num
  have hxi1 : ‖xiGap W gx gy γ z0 0 1‖ ^ 2 = (1638449919881 / 16384000000 : ℝ) ^ 2 := by
    rw [xiGap_succ hW_gap.isBalancedConsensus 0 0, xiGap_zero, sub_zero, norm_sq_joint]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, nodeAvg_fin2_joint_fst, nodeAvg_fin2_joint_snd,
      stackedGrad_apply, saddleGrad_apply, hz10_1, hz10_2, hz11_1, hz11_2]
    simp [z0, γ, gx, gy, μ, b]; norm_num
  have hpsi : sourceDogtLyapunov W gx gy L γ z0 0 0 < sourceDogtLyapunov W gx gy L γ z0 0 1 := by
    rw [sourceDogtLyapunov_def, sourceDogtLyapunov_def, sourceLyapC1_def, sourceLyapC2_def,
      hρ, hxi0, hxi1, dogtZ_zero, dogtZPrev_zero, sub_self, norm_zero, dogtZPrev_succ,
      dogtZ_zero, norm_sub_constVec_nodeAvg_sq_fin2_joint,
      norm_sub_constVec_nodeAvg_sq_fin2_joint, norm_sub_constVec_nodeAvg_sq_fin2_joint,
      norm_sub_constVec_nodeAvg_sq_fin2_joint, norm_sub_sq_fin2_joint, dogtR_zero,
      hz10_1, hz10_2, hz11_1, hz11_2, hr10_1, hr10_2, hr11_1, hr11_2]
    simp [z0, γ, L, μ, b, gx, gy, stackedGrad_apply, saddleGrad_apply]; norm_num
  have hpsi0_pos : 0 < sourceDogtLyapunov W gx gy L γ z0 0 0 := by
    rw [sourceDogtLyapunov_def, sourceLyapC1_def, sourceLyapC2_def, hρ, hxi0,
      dogtZ_zero, dogtZPrev_zero, sub_self, norm_zero,
      norm_sub_constVec_nodeAvg_sq_fin2_joint, norm_sub_constVec_nodeAvg_sq_fin2_joint,
      dogtR_zero]
    simp [z0, γ, L, μ, b, gx, gy, stackedGrad_apply, saddleGrad_apply]; norm_num
  have hrate_lt : 1 - min (3 * γ * μ / 4) ((1 - spectralGapSq W) / 8) < 1 := by
    rw [hρ]
    have hm : 0 < min (3 * γ * μ / 4) ((1 - 1 / 4 : ℝ) / 8) := by
      simp only [lt_min_iff, γ, μ]; norm_num
    linarith
  refine ⟨hW_gap, symGossipFin2_isSymm (3 / 4) (1 / 4),
    symGossipFin2_posSemidef (by norm_num) (by norm_num), hconv, hsmooth, hsaddle, ?_, hpsi, ?_⟩
  · rw [hsqrtρ, hρ]; simp only [le_min_iff, γ, L]; norm_num
  · rw [pow_one]; nlinarith

end TheoremOneErratum

/-! ### 9. Accelerated Consensus Protocol and Weight Matrix -/

section AcceleratedErratum

/-- `Matrix.nearBipartiteGossipFin2` satisfies `HasConsensusGap` and is symmetric, yet one step of
the Liu–Morse accelerated consensus matrix amplifies the squared spectral disagreement strictly
above `1`. -/
theorem erratum_acc_nonpsd :
    HasConsensusGap Matrix.nearBipartiteGossipFin2 ∧
      Matrix.nearBipartiteGossipFin2.IsSymm ∧
      1 < spectralGapSq
        (Matrix.liuMorseMatrix Matrix.nearBipartiteGossipFin2
          (Polynomial.chebyshevGossipMomentum
            (spectralGapSq Matrix.nearBipartiteGossipFin2)) 1) := by
  have hsymm : Matrix.nearBipartiteGossipFin2.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hlt := Matrix.one_lt_l2OpNorm_liuMorseMatrix_nearBipartiteGossipFin2_one
  refine ⟨nearBipartite_hasConsensusGap, hsymm, ?_⟩
  rw [spectralGapSq_def, spectralGapSq_def]; nlinarith

/-- On the symmetric PSD doubly stochastic matrix `W₁ = [[9/10, 1/10], [1/10, 9/10]]`
(`spectralGapSq W₁ = 16 / 25`, `η = 1 / 4`), the prescribed communication round count is
`T = 2`, at which `spectralGapSq (M_2) = 1 / 4` strictly exceeds the stated upper bound
`2 * (1 - √(1 - √ρ_W)) ^ (2 * T)`. -/
theorem erratum_acc_psd_bound_fail :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (9 / 10 : ℝ) else 1 / 10
    let ρ₁ := spectralGapSq W₁
    let η₁ := Polynomial.chebyshevGossipMomentum ρ₁
    let T₁ := ⌈Real.log 2 / Real.sqrt (1 - Real.sqrt ρ₁)⌉₊
    HasConsensusGap W₁ ∧
      W₁.IsSymm ∧
      W₁.PosSemidef ∧
      T₁ = 2 ∧
      2 * (1 - Real.sqrt (1 - Real.sqrt ρ₁)) ^ (2 * T₁) <
        spectralGapSq (Matrix.liuMorseMatrix W₁ η₁ T₁) := by
  intro W₁ ρ₁ η₁ T₁
  have hρ : ρ₁ = 16 / 25 := by
    change spectralGapSq
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (9 / 10 : ℝ) else 1 / 10) = _
    rw [symGossipFin2_spectralGapSq (by norm_num)]; norm_num
  have hsqrtρ : Real.sqrt ρ₁ = 4 / 5 := by
    rw [hρ, show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : η₁ = 1 / 4 := by
    change Polynomial.chebyshevGossipMomentum ρ₁ = _
    rw [hρ, Polynomial.chebyshevGossipMomentum_def,
      show (1 - 16 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hT : T₁ = 2 := by
    change ⌈Real.log 2 / Real.sqrt (1 - Real.sqrt ρ₁)⌉₊ = 2
    rw [hsqrtρ, show (1 - 4 / 5 : ℝ) = 1 / 5 by norm_num]
    exact ceil_log_two_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨symGossipFin2_hasConsensusGap (by norm_num) (by norm_num) (by norm_num),
    symGossipFin2_isSymm (9 / 10) (1 / 10),
    symGossipFin2_posSemidef (by norm_num) (by norm_num), hT, ?_⟩
  rw [hT, hη, hsqrtρ, show (1 - 4 / 5 : ℝ) = 1 / 5 by norm_num]
  have hM2 : spectralGapSq (Matrix.liuMorseMatrix W₁ (1 / 4) 2) = 1 / 4 := by
    change spectralGapSq (Matrix.liuMorseMatrix
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (9 / 10 : ℝ) else 1 / 10) (1 / 4) 2) = _
    rw [spectralGapSq_liuMorseMatrix_symGossipFin2 (by norm_num)]
    simp only [liuMorseScalar]; norm_num
  rw [hM2]
  have hs_gt : (11 / 25 : ℝ) < Real.sqrt (1 / 5 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_le : Real.sqrt (1 / 5 : ℝ) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
  have hpow : (1 - Real.sqrt (1 / 5 : ℝ)) ^ 4 < (14 / 25 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  norm_num at hpow ⊢; linarith

/-- On the symmetric PSD doubly stochastic matrix `W₂ = [[196/197, 1/197], [1/197, 196/197]]`
(`spectralGapSq W₂ = (195 / 197) ^ 2`, `η = 169 / 225`), the prescribed communication round count
is `T = 7`, at which `spectralGapSq (M_7)` strictly exceeds `1 / 2` (so `1 - ρ_M < 1 / 2`) and
also strictly exceeds `2 * (1 - √(1 - √ρ_W)) ^ (2 * T)`. -/
theorem erratum_acc_psd_half_fail :
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (196 / 197 : ℝ) else 1 / 197
    let ρ₂ := spectralGapSq W₂
    let η₂ := Polynomial.chebyshevGossipMomentum ρ₂
    let T₂ := ⌈Real.log 2 / Real.sqrt (1 - Real.sqrt ρ₂)⌉₊
    HasConsensusGap W₂ ∧
      W₂.IsSymm ∧
      W₂.PosSemidef ∧
      T₂ = 7 ∧
      1 / 2 < spectralGapSq (Matrix.liuMorseMatrix W₂ η₂ T₂) ∧
      2 * (1 - Real.sqrt (1 - Real.sqrt ρ₂)) ^ (2 * T₂) <
        spectralGapSq (Matrix.liuMorseMatrix W₂ η₂ T₂) := by
  intro W₂ ρ₂ η₂ T₂
  have hρ : ρ₂ = (195 / 197 : ℝ) ^ 2 := by
    change spectralGapSq
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (196 / 197 : ℝ) else 1 / 197) = _
    rw [symGossipFin2_spectralGapSq (by norm_num)]; norm_num
  have hsqrtρ : Real.sqrt ρ₂ = 195 / 197 := by
    rw [hρ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 195 / 197)]
  have hη : η₂ = 169 / 225 := by
    change Polynomial.chebyshevGossipMomentum ρ₂ = _
    rw [hρ, Polynomial.chebyshevGossipMomentum_def,
      show (1 - (195 / 197 : ℝ) ^ 2) = (28 / 197) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hT : T₂ = 7 := by
    change ⌈Real.log 2 / Real.sqrt (1 - Real.sqrt ρ₂)⌉₊ = 7
    rw [hsqrtρ, show (1 - 195 / 197 : ℝ) = 2 / 197 by norm_num]
    exact ceil_log_two_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM7_gt : 1 / 2 < spectralGapSq (Matrix.liuMorseMatrix W₂ η₂ 7) := by
    rw [hη]
    change 1 / 2 < spectralGapSq (Matrix.liuMorseMatrix
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (196 / 197 : ℝ) else 1 / 197) (169 / 225) 7)
    rw [spectralGapSq_liuMorseMatrix_symGossipFin2 (by norm_num)]
    have hval : liuMorseScalar ((196 / 197 : ℝ) - 1 / 197) (169 / 225) 7 =
        1819706993 / 2562890625 := by
      simp only [liuMorseScalar]; norm_num
    rw [hval]; norm_num
  refine ⟨symGossipFin2_hasConsensusGap (by norm_num) (by norm_num) (by norm_num),
    symGossipFin2_isSymm (196 / 197) (1 / 197),
    symGossipFin2_posSemidef (by norm_num) (by norm_num), hT, by rw [hT]; exact hM7_gt, ?_⟩
  rw [hT, hsqrtρ, show (1 - 195 / 197 : ℝ) = 2 / 197 by norm_num]
  have hs_gt : (1 / 10 : ℝ) < Real.sqrt (2 / 197 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_le : Real.sqrt (2 / 197 : ℝ) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
  have hpow : (1 - Real.sqrt (2 / 197 : ℝ)) ^ 14 < (9 / 10 : ℝ) ^ 14 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have hupper : 2 * (1 - Real.sqrt (2 / 197 : ℝ)) ^ (2 * 7) < 1 / 2 := by
    norm_num at hpow ⊢; linarith
  exact hupper.trans hM7_gt

end AcceleratedErratum

end Papers.arxiv_2508_21431

end
