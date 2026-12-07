module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Preliminaries: Rank-One Projectors, Functional Calculus, and Privacy Mechanisms

Foundational definitions, structural equivalences, functional-calculus evaluations, and
Loewner-order characterizations for quantum and classical locally differentially private (QLDP and
LDP) mechanisms, corresponding to Sections II.A and II.B of Nam, Park, Lee, and Bae
(`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.AsymptoticsApprox`: small-`ε` asymptotic equivalence `f(ε) ≈ g(ε)`.
- `Papers.arxiv_2501_10152.rankOneMat`,
  `Papers.arxiv_2501_10152.posSemidef_of_re_dotProduct_nonneg`,
  `Papers.arxiv_2501_10152.cfc_smul_proj_add_smul_one_sub`,
  `Papers.arxiv_2501_10152.cfc_diagonal_ofReal`: rank-one projectors `|ψ⟩⟨ψ|`, Hermitian
  quadratic-form positivity criterion, and continuous functional calculus on two-level orthogonal
  projections and real diagonal matrices.
- `Papers.arxiv_2501_10152.IsPOVM`, `Papers.arxiv_2501_10152.IsCQChannel`,
  `Papers.arxiv_2501_10152.IsQLDP`, `Papers.arxiv_2501_10152.isQLDP_iff_loewner`,
  `Papers.arxiv_2501_10152.IsRowStochastic`, `Papers.arxiv_2501_10152.IsLDP`,
  `Papers.arxiv_2501_10152.isLDP_iff_isPureDP`, `Papers.arxiv_2501_10152.diagChannel`,
  `Papers.arxiv_2501_10152.isQLDP_diagChannel_iff`: POVMs, classical-quantum channels, `ε`-QLDP
  and `ε`-LDP privacy mechanisms, Loewner order characterization, and classical-diagonal embedding.

## Source correspondence

- `draft.tex`, Section `\label{sec:preliminaries}`, Subsections
  `Notations` and `Quantum local differential privacy` (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Set Topology
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2501_10152

/-! ### Section 1: Asymptotic Equivalence, Rank-One Projectors, and Functional Calculus -/

section RankOneAndFunctionalCalculus

/-- Small-parameter asymptotic equivalence `f(ε) ≈ g(ε)` as `ε → 0⁺`, meaning
`lim_{ε → 0⁺} f(ε) / g(ε) = 1`. -/
def AsymptoticsApprox (f g : ℝ → ℝ) : Prop :=
  Tendsto (fun ε ↦ f ε / g ε) (nhdsWithin 0 (Ioi 0)) (nhds 1)

/-- Definitional unfolding of `AsymptoticsApprox`. -/
theorem asymptoticsApprox_def (f g : ℝ → ℝ) :
    AsymptoticsApprox f g = Tendsto (fun ε ↦ f ε / g ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := rfl

/-- Characterization of `AsymptoticsApprox` as right-hand limit of `f / g` equal to `1`. -/
@[simp, grind =]
theorem asymptoticsApprox_iff (f g : ℝ → ℝ) :
    AsymptoticsApprox f g ↔ Tendsto (fun ε ↦ f ε / g ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
  Iff.rfl

/-- Rank-one matrix `|ψ⟩⟨ψ|` associated with a vector `ψ : EuclideanSpace ℂ (Fin d)`, having
`(i, j)` entry `ψ i * star (ψ j)`. -/
def rankOneMat {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

/-- Definitional unfolding of `rankOneMat`. -/
theorem rankOneMat_def {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    rankOneMat ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) := rfl

/-- Entrywise evaluation of `rankOneMat`. -/
@[simp, grind =]
theorem rankOneMat_apply {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) (i j : Fin d) :
    rankOneMat ψ i j = ψ i * star (ψ j) := rfl

/-- A Hermitian complex matrix `H` is positive semidefinite if `Re(uᴴ H u) ≥ 0` for every
vector `u : n → ℂ`. -/
theorem posSemidef_of_re_dotProduct_nonneg {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hquad : ∀ u : n → ℂ, 0 ≤ RCLike.re (star u ⬝ᵥ (H *ᵥ u))) :
    H.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun u ↦ ?_
  refine RCLike.nonneg_iff.mpr ⟨hquad u, ?_⟩
  have hconj : star (star u ⬝ᵥ (H *ᵥ u)) = star u ⬝ᵥ (H *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (H j i) = H i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
    rw [hij]
    ring
  have him : -(star u ⬝ᵥ (H *ᵥ u)).im = (star u ⬝ᵥ (H *ᵥ u)).im := by
    simpa [Complex.star_def] using congrArg Complex.im hconj
  exact show (star u ⬝ᵥ (H *ᵥ u)).im = 0 by linarith

/-- `rankOneMat ψ` is Hermitian for every `ψ`. -/
theorem rankOneMat_isHermitian {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    (rankOneMat ψ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- `rankOneMat ψ` is positive semidefinite for every `ψ`. -/
theorem rankOneMat_posSemidef {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    (rankOneMat ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rankOneMat_isHermitian ψ) fun x ↦ ?_
  have hsum : star x ⬝ᵥ (rankOneMat ψ *ᵥ x) =
      (∑ i : Fin d, star (x i) * ψ.ofLp i) * star (∑ i : Fin d, star (x i) * ψ.ofLp i) := by
    simp only [dotProduct, Matrix.mulVec, rankOneMat_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, RCLike.star_def, RCLike.mul_conj]
  simp [Complex.nonneg_iff]

/-- For a unit vector `ψ`, `1 - |ψ⟩⟨ψ|` is positive semidefinite. -/
theorem one_sub_rankOneMat_posSemidef {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    (1 - rankOneMat ψ).PosSemidef := by
  refine posSemidef_of_re_dotProduct_nonneg (Matrix.isHermitian_one.sub (rankOneMat_isHermitian ψ))
    fun u ↦ ?_
  let w : EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 (Fin d → ℂ)).symm u
  have hw : ∀ k, w.ofLp k = u k := fun _ ↦ rfl
  have h1 : star u ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ u) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj]
    rfl
  have h2 : star u ⬝ᵥ (rankOneMat ψ *ᵥ u) = ((‖⟪w, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hsum : star u ⬝ᵥ (rankOneMat ψ *ᵥ u) = ⟪w, ψ⟫_ℂ * star ⟪w, ψ⟫_ℂ := by
      simp only [dotProduct, Matrix.mulVec, rankOneMat_apply, Pi.star_apply,
        EuclideanSpace.inner_eq_star_dotProduct, hw, Finset.mul_sum, Finset.sum_mul,
        RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, RCLike.star_def, RCLike.mul_conj]
    push_cast
    rfl
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_sub]
  have hre : RCLike.re ((‖w‖ ^ 2 - ‖⟪w, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ‖w‖ ^ 2 - ‖⟪w, ψ⟫_ℂ‖ ^ 2 :=
    RCLike.ofReal_re _
  rw [hre]
  have hcs : ‖⟪w, ψ⟫_ℂ‖ ≤ ‖w‖ := by simpa [hψ] using norm_inner_le_norm w ψ
  nlinarith [norm_nonneg w, norm_nonneg ⟪w, ψ⟫_ℂ]

/-- The trace of `rankOneMat ψ` equals `(‖ψ‖ ^ 2 : ℂ)`. -/
theorem trace_rankOneMat {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    (rankOneMat ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  rw [Matrix.trace, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp only [Matrix.diag_apply, rankOneMat_apply, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj]
  rfl

/-- For a unit vector `ψ`, `rankOneMat ψ` has trace `1`. -/
@[simp]
theorem trace_rankOneMat_of_norm_eq_one {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    (rankOneMat ψ).trace = 1 := by
  rw [trace_rankOneMat, hψ]; norm_num

/-- For a unit vector `ψ`, `rankOneMat ψ` is a density matrix. -/
theorem isDensityMatrix_rankOneMat {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    (rankOneMat ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨rankOneMat_posSemidef ψ, trace_rankOneMat_of_norm_eq_one hψ⟩

/-- Product of two rank-one matrices `|ψ⟩⟨ψ| * |φ⟩⟨φ|`. -/
theorem rankOneMat_mul_rankOneMat {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) :
    rankOneMat ψ * rankOneMat φ =
      ⟪ψ, φ⟫_ℂ • Matrix.of (fun i j ↦ ψ i * star (φ j)) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For a unit vector `ψ`, `rankOneMat ψ` is idempotent. -/
theorem rankOneMat_mul_self_of_norm_eq_one {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) : rankOneMat ψ * rankOneMat ψ = rankOneMat ψ := by
  rw [rankOneMat_mul_rankOneMat, inner_self_eq_norm_sq_to_K, hψ]
  ext i j; simp [rankOneMat_apply]

/-- Trace of the product of two rank-one matrices equals `‖⟪ψ, φ⟫_ℂ‖ ^ 2`. -/
theorem trace_rankOneMat_mul_rankOneMat {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) :
    (rankOneMat ψ * rankOneMat φ).trace = (‖⟪ψ, φ⟫_ℂ‖ ^ 2 : ℂ) := by
  rw [rankOneMat_mul_rankOneMat, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.of_apply]
  have htr : ∑ i : Fin d, ψ.ofLp i * star (φ.ofLp i) = ⟪φ, ψ⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def]
  rw [htr, ← inner_conj_symm, mul_comm, RCLike.mul_conj, Complex.norm_conj, norm_inner_symm]
  rfl

/-- Real part of `Tr(|ψ⟩⟨ψ| |φ⟩⟨φ|)` equals `‖⟪ψ, φ⟫_ℂ‖ ^ 2`. -/
theorem re_trace_rankOneMat_mul_rankOneMat {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) :
    RCLike.re (rankOneMat ψ * rankOneMat φ).trace = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by
  rw [trace_rankOneMat_mul_rankOneMat, ← Complex.ofReal_pow]
  exact RCLike.ofReal_re _

/-- Expectation trace formula `Tr(A |ψ⟩⟨ψ|) = ψᴴ A ψ`. -/
theorem trace_mul_rankOneMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    (A * rankOneMat ψ).trace = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, rankOneMat_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma pow_smul_proj_add_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPi : P * P = P) (a b : ℝ) (k : ℕ) :
    ((a : ℂ) • P + (b : ℂ) • (1 - P)) ^ k =
      ((a ^ k : ℝ) : ℂ) • P + ((b ^ k : ℝ) : ℂ) • (1 - P) := by
  have h1P : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hPi]; abel
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPi, sub_self]
  have h1P_P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPi, sub_self]
  induction k with
  | zero =>
    simp only [pow_zero, Complex.ofReal_one, one_smul, add_sub_cancel]
  | succ m ihm =>
    rw [pow_succ', ihm, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hPi, h1P, hP1, h1P_P, smul_zero,
      add_zero, zero_add, ← Complex.ofReal_mul, ← pow_succ]

private lemma aeval_smul_proj_add_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPi : P * P = P) (a b : ℝ) (q : ℝ[X]) :
    aeval ((a : ℂ) • P + (b : ℂ) • (1 - P)) (q.map (algebraMap ℝ ℂ)) =
      ((Polynomial.eval a q : ℝ) : ℂ) • P + ((Polynomial.eval b q : ℝ) : ℂ) • (1 - P) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, map_add, ih₁, ih₂, Polynomial.eval_add, Polynomial.eval_add,
      Complex.ofReal_add, Complex.ofReal_add, add_smul, add_smul]
    abel
  | monomial k c =>
    rw [Polynomial.map_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, pow_smul_proj_add_smul_one_sub hPi, smul_add, smul_smul, smul_smul,
      Polynomial.eval_monomial, Polynomial.eval_monomial]
    simp [Complex.ofReal_mul]

/-- Continuous functional calculus of `a • P + b • (1 - P)` for a Hermitian idempotent `P`
evaluates `f` at `a` on `P` and at `b` on `1 - P`. -/
theorem cfc_smul_proj_add_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPh : P.IsHermitian) (hPi : P * P = P) (a b : ℝ) (f : ℝ → ℝ) :
    cfc f ((a : ℂ) • P + (b : ℂ) • (1 - P)) =
      (f a : ℂ) • P + (f b : ℂ) • (1 - P) := by
  classical
  let A : Matrix n n ℂ := (a : ℂ) • P + (b : ℂ) • (1 - P)
  have hAh : A.IsHermitian := by
    dsimp only [A]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
    simp
  have hspec : spectrum ℝ A ⊆ {a, b} := by
    intro t ht
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hta : (t : ℂ) - a ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hnot.1)
    have htb : (t : ℂ) - b ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hnot.2)
    let invM : Matrix n n ℂ := ((t : ℂ) - a)⁻¹ • P + ((t : ℂ) - b)⁻¹ • (1 - P)
    have h1P : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hPi]; abel
    have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPi, sub_self]
    have h1P_P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPi, sub_self]
    have htA : algebraMap ℝ (Matrix n n ℂ) t - A =
        ((t : ℂ) - a) • P + ((t : ℂ) - b) • (1 - P) := by
      rw [Algebra.algebraMap_eq_smul_one]
      have h1 : (t : ℂ) • (1 : Matrix n n ℂ) = (t : ℂ) • P + (t : ℂ) • (1 - P) := by
        rw [← smul_add, add_sub_cancel]
      change (t : ℂ) • (1 : Matrix n n ℂ) - ((a : ℂ) • P + (b : ℂ) • (1 - P)) = _
      rw [h1, sub_smul, sub_smul]
      abel
    have hmul1 : (algebraMap ℝ (Matrix n n ℂ) t - A) * invM = 1 := by
      rw [htA]
      dsimp only [invM]
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hPi, h1P, hP1, h1P_P, smul_zero,
        add_zero, zero_add]
      rw [inv_mul_cancel₀ hta, inv_mul_cancel₀ htb, one_smul, one_smul, add_sub_cancel]
    have hmul2 : invM * (algebraMap ℝ (Matrix n n ℂ) t - A) = 1 := by
      rw [htA]
      dsimp only [invM]
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hPi, h1P, hP1, h1P_P, smul_zero,
        add_zero, zero_add]
      rw [mul_inv_cancel₀ hta, mul_inv_cancel₀ htb, one_smul, one_smul, add_sub_cancel]
    exact ht ⟨⟨algebraMap ℝ (Matrix n n ℂ) t - A, invM, hmul1, hmul2⟩, rfl⟩
  let s : Finset ℝ := {a, b}
  let q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ ℂ)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hAh.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simpa [s] using hspec ht)).symm
  change cfc f A = _
  rw [hcfc, aeval_smul_proj_add_smul_one_sub hPi a b q,
    hq a (by simp [s]), hq b (by simp [s])]

private lemma pow_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (k : ℕ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)) ^ k = Matrix.diagonal fun i ↦ ((d i ^ k : ℝ) : ℂ) := by
  induction k with
  | zero =>
    ext i j
    simp only [pow_zero, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  | succ m ihm =>
    rw [pow_succ', ihm, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with h <;> simp [pow_succ']

/-- Continuous functional calculus of a real diagonal matrix applies `f` entrywise. -/
theorem cfc_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : ℂ)) = Matrix.diagonal fun i ↦ (f (d i) : ℂ) := by
  classical
  let A : Matrix n n ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hAh : A.IsHermitian := by
    ext i j
    dsimp only [A]
    rw [Matrix.conjTranspose_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hspec : spectrum ℝ A ⊆ Finset.univ.image d := by
    intro t ht
    by_contra hnot
    have hnot' : ∀ i, d i ≠ t := fun i hi ↦
      hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    let invM : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((t : ℂ) - d i)⁻¹
    have htne : ∀ i, (t : ℂ) - d i ≠ 0 := fun i ↦ by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (hnot' i)))
    have hdiag_sub : algebraMap ℝ (Matrix n n ℂ) t - A =
        Matrix.diagonal fun i ↦ (t : ℂ) - d i := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j
      dsimp only [A]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with h <;> simp [h]
    have hmul1 : (algebraMap ℝ (Matrix n n ℂ) t - A) * invM = 1 := by
      rw [hdiag_sub, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact mul_inv_cancel₀ (htne i)
      · rfl
    have hmul2 : invM * (algebraMap ℝ (Matrix n n ℂ) t - A) = 1 := by
      rw [hdiag_sub, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact inv_mul_cancel₀ (htne i)
      · rfl
    exact ht ⟨⟨algebraMap ℝ (Matrix n n ℂ) t - A, invM, hmul1, hmul2⟩, rfl⟩
  let s : Finset ℝ := Finset.univ.image d
  let q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (injOn_id _) ht
  have haeval : ∀ p : ℝ[X], aeval A (p.map (algebraMap ℝ ℂ)) =
      Matrix.diagonal fun i ↦ ((Polynomial.eval (d i) p : ℝ) : ℂ) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.map_add, map_add, ih₁, ih₂]
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Polynomial.eval_add, Complex.ofReal_add]
      split_ifs <;> simp
    | monomial k c =>
      rw [Polynomial.map_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
      change (c : ℂ) • (Matrix.diagonal fun i ↦ (d i : ℂ)) ^ k = _
      rw [pow_diagonal_ofReal]
      ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, Polynomial.eval_monomial, smul_eq_mul,
        Complex.ofReal_mul]
      split_ifs <;> simp
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ ℂ)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hAh.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (hspec ht)).symm
  change cfc f A = _
  rw [hcfc, haeval]
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · rw [hq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))]
  · rfl

end RankOneAndFunctionalCalculus

/-! ### Section 2: QLDP and LDP Privacy Mechanisms -/

section PrivacyMechanisms

/-- A family of `d × d` complex matrices `{Λ_y}_{y ∈ Y}` is a positive operator-valued measure
(POVM) if each `Λ_y` is positive semidefinite and `∑ y, Λ_y = 1`. -/
def IsPOVM {d : ℕ} {Y : Type*} [Fintype Y] (Λ : Y → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ y, (Λ y).PosSemidef) ∧ ∑ y, Λ y = 1

/-- Definitional unfolding of `IsPOVM`. -/
theorem isPOVM_def {d : ℕ} {Y : Type*} [Fintype Y] (Λ : Y → Matrix (Fin d) (Fin d) ℂ) :
    IsPOVM Λ = ((∀ y, (Λ y).PosSemidef) ∧ ∑ y, Λ y = 1) := rfl

/-- Characterization of `IsPOVM`. -/
@[simp, grind =]
theorem isPOVM_iff {d : ℕ} {Y : Type*} [Fintype Y] (Λ : Y → Matrix (Fin d) (Fin d) ℂ) :
    IsPOVM Λ ↔ (∀ y, (Λ y).PosSemidef) ∧ ∑ y, Λ y = 1 := Iff.rfl

/-- A classical-quantum (CQ) channel `Q : Fin v → D(ℂ^d)` assigns a density matrix `Q x` to each
input `x : Fin v`. -/
def IsCQChannel {v d : ℕ} (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ x, (Q x).IsDensityMatrix

/-- Definitional unfolding of `IsCQChannel`. -/
theorem isCQChannel_def {v d : ℕ} (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    IsCQChannel Q = ∀ x, (Q x).IsDensityMatrix := rfl

/-- Characterization of `IsCQChannel`. -/
@[simp, grind =]
theorem isCQChannel_iff {v d : ℕ} (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    IsCQChannel Q ↔ ∀ x, (Q x).IsDensityMatrix := Iff.rfl

/-- An `ε`-quantum locally differentially private (`ε`-QLDP) mechanism is a CQ channel
`Q : Fin v → D(ℂ^d)` such that for every finite POVM `{Λ_y}` and all `x, x', y`,
`Tr(Λ_y Q_x) ≤ e^ε Tr(Λ_y Q_{x'})`. -/
def IsQLDP {v d : ℕ} (ε : ℝ) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsCQChannel Q ∧
    ∀ {Y : Type} [Fintype Y] (Λ : Y → Matrix (Fin d) (Fin d) ℂ), IsPOVM Λ →
      ∀ x x' y, RCLike.re (Λ y * Q x).trace ≤ Real.exp ε * RCLike.re (Λ y * Q x').trace

/-- Definitional unfolding of `IsQLDP`. -/
theorem isQLDP_def {v d : ℕ} (ε : ℝ) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    IsQLDP ε Q = (IsCQChannel Q ∧
      ∀ {Y : Type} [Fintype Y] (Λ : Y → Matrix (Fin d) (Fin d) ℂ), IsPOVM Λ →
        ∀ x x' y, RCLike.re (Λ y * Q x).trace ≤ Real.exp ε * RCLike.re (Λ y * Q x').trace) := rfl

/-- Characterization of `IsQLDP`. -/
@[simp, grind =]
theorem isQLDP_iff {v d : ℕ} (ε : ℝ) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    IsQLDP ε Q ↔ IsCQChannel Q ∧
      ∀ {Y : Type} [Fintype Y] (Λ : Y → Matrix (Fin d) (Fin d) ℂ), IsPOVM Λ →
        ∀ x x' y, RCLike.re (Λ y * Q x).trace ≤ Real.exp ε * RCLike.re (Λ y * Q x').trace :=
  Iff.rfl

/-- `IsQLDP` implies the measurement trace inequality for POVMs indexed by any finite type
`Y : Type*` in any universe. -/
theorem IsQLDP.trace_le {v d : ℕ} {ε : ℝ} {Q : Fin v → Matrix (Fin d) (Fin d) ℂ}
    (hQ : IsQLDP ε Q) {Y : Type*} [Fintype Y] {Λ : Y → Matrix (Fin d) (Fin d) ℂ}
    (hΛ : IsPOVM Λ) (x x' : Fin v) (y : Y) :
    RCLike.re (Λ y * Q x).trace ≤ Real.exp ε * RCLike.re (Λ y * Q x').trace := by
  let e : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let Λ' : Fin (Fintype.card Y) → Matrix (Fin d) (Fin d) ℂ := fun i ↦ Λ (e.symm i)
  have hΛ' : IsPOVM Λ' := by
    refine ⟨fun i ↦ hΛ.1 (e.symm i), ?_⟩
    rw [← hΛ.2]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have h := hQ.2 Λ' hΛ' x x' (e y)
  simpa only [Λ', e.symm_apply_apply] using h

private lemma re_trace_mul_nonneg_of_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  have hA1 : A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A hA.1.isSelfAdjoint).symm
  have hB1 : B = cfc (fun x : ℝ ↦ x) B := (cfc_id' ℝ B hB.1.isSelfAdjoint).symm
  rw [hA1, hB1, Matrix.IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _)

/-- Loewner-order characterization of `ε`-QLDP: `Q` is `ε`-QLDP if and only if `Q` is a CQ channel
and `Q_x ≤ e^ε Q_{x'}` (i.e., `e^ε Q_{x'} - Q_x` is positive semidefinite) for all `x, x'`. -/
theorem isQLDP_iff_loewner {v d : ℕ} (ε : ℝ) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    IsQLDP ε Q ↔ IsCQChannel Q ∧ ∀ x x', ((Real.exp ε : ℂ) • Q x' - Q x).PosSemidef := by
  refine ⟨fun hQ ↦ ⟨hQ.1, fun x x' ↦ ?_⟩, fun ⟨hCQ, hloew⟩ ↦ ⟨hCQ, fun Λ hΛ x x' y ↦ ?_⟩⟩
  · have hHerm : ((Real.exp ε : ℂ) • Q x' - Q x).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        (hQ.1 x').isHermitian.eq, (hQ.1 x).isHermitian.eq, RCLike.star_def,
        Complex.conj_ofReal]
    refine posSemidef_of_re_dotProduct_nonneg hHerm fun u ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp
    · let nrm : ℝ := ‖(WithLp.equiv 2 (Fin d → ℂ)).symm u‖
      have hnrm_pos : 0 < nrm := norm_pos_iff.mpr fun h0 ↦ hu (congrArg (WithLp.equiv 2 _) h0)
      let ψ : EuclideanSpace ℂ (Fin d) := (nrm⁻¹ : ℂ) • (WithLp.equiv 2 (Fin d → ℂ)).symm u
      have hψ : ‖ψ‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnrm_pos.le]
        exact inv_mul_cancel₀ hnrm_pos.ne'
      let P : Matrix (Fin d) (Fin d) ℂ := rankOneMat ψ
      let Λ : Fin 2 → Matrix (Fin d) (Fin d) ℂ := ![P, 1 - P]
      have hΛ : IsPOVM Λ := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i
          · exact rankOneMat_posSemidef ψ
          · exact one_sub_rankOneMat_posSemidef hψ
        · simp [Λ]
      have htr := hQ.2 Λ hΛ x x' 0
      simp only [Λ, Matrix.cons_val_zero] at htr
      have hexp : ∀ M : Matrix (Fin d) (Fin d) ℂ,
          RCLike.re (P * M).trace = nrm ^ (-2 : ℝ) * RCLike.re (star u ⬝ᵥ (M *ᵥ u)) := by
        intro M
        have hcyc : (P * M).trace = (M * rankOneMat ψ).trace := Matrix.trace_mul_comm P M
        rw [hcyc, trace_mul_rankOneMat]
        have hvec : ψ.ofLp = (nrm⁻¹ : ℂ) • u := rfl
        have hquad : star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) =
            ((nrm ^ (-2 : ℝ) : ℝ) : ℂ) * (star u ⬝ᵥ (M *ᵥ u)) := by
          rw [hvec, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            smul_eq_mul, RCLike.star_def, map_inv₀, Complex.conj_ofReal]
          have hpow : (nrm⁻¹ : ℂ) * (nrm⁻¹ : ℂ) = ((nrm ^ (-2 : ℝ) : ℝ) : ℂ) := by
            rw [Real.rpow_neg hnrm_pos.le, Real.rpow_two, sq, mul_inv]
            push_cast; rfl
          rw [← mul_assoc, hpow]
        rw [hquad]
        exact RCLike.re_ofReal_mul _ _
      have h1 := hexp (Q x)
      have h2 := hexp (Q x')
      have hpos_pow : 0 < nrm ^ (-2 : ℝ) := Real.rpow_pos_of_pos hnrm_pos _
      have hquad_le : RCLike.re (star u ⬝ᵥ (Q x *ᵥ u)) ≤
          Real.exp ε * RCLike.re (star u ⬝ᵥ (Q x' *ᵥ u)) := by
        rw [h1, h2] at htr
        nlinarith
      have hsub_quad : star u ⬝ᵥ (((Real.exp ε : ℂ) • Q x' - Q x) *ᵥ u) =
          (Real.exp ε : ℂ) * (star u ⬝ᵥ (Q x' *ᵥ u)) - (star u ⬝ᵥ (Q x *ᵥ u)) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hre : RCLike.re ((Real.exp ε : ℂ) * (star u ⬝ᵥ (Q x' *ᵥ u))) =
          Real.exp ε * RCLike.re (star u ⬝ᵥ (Q x' *ᵥ u)) := RCLike.re_ofReal_mul _ _
      rw [hsub_quad, map_sub, hre]
      linarith
  · have hnonneg := re_trace_mul_nonneg_of_posSemidef (hΛ.1 y) (hloew x x')
    have hre : RCLike.re ((Real.exp ε : ℂ) * (Λ y * Q x').trace) =
        Real.exp ε * RCLike.re (Λ y * Q x').trace := RCLike.re_ofReal_mul _ _
    rw [Matrix.mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, map_sub,
      smul_eq_mul, hre] at hnonneg
    linarith

/-- A real `v × b` matrix `q` is row stochastic if all entries are nonnegative and every row
sums to `1`. -/
def IsRowStochastic {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) : Prop :=
  (∀ x y, 0 ≤ q x y) ∧ ∀ x, ∑ y, q x y = 1

/-- Definitional unfolding of `IsRowStochastic`. -/
theorem isRowStochastic_def {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) :
    IsRowStochastic q = ((∀ x y, 0 ≤ q x y) ∧ ∀ x, ∑ y, q x y = 1) := rfl

/-- Characterization of `IsRowStochastic`. -/
@[simp, grind =]
theorem isRowStochastic_iff {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) :
    IsRowStochastic q ↔ (∀ x y, 0 ≤ q x y) ∧ ∀ x, ∑ y, q x y = 1 := Iff.rfl

/-- Bridge between `IsRowStochastic` and `InformationTheory.IsDiscreteMarkovKernel`. -/
theorem isRowStochastic_iff_isDiscreteMarkovKernel {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) :
    IsRowStochastic q ↔ InformationTheory.IsDiscreteMarkovKernel q :=
  InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.symm

/-- An `ε`-locally differentially private (`ε`-LDP) classical mechanism is a row stochastic
matrix `q : Matrix (Fin v) (Fin b) ℝ` satisfying `q x y ≤ e^ε q x' y` for all `x, x', y`. -/
def IsLDP {v b : ℕ} (ε : ℝ) (q : Matrix (Fin v) (Fin b) ℝ) : Prop :=
  IsRowStochastic q ∧ ∀ x x' y, q x y ≤ Real.exp ε * q x' y

/-- Definitional unfolding of `IsLDP`. -/
theorem isLDP_def {v b : ℕ} (ε : ℝ) (q : Matrix (Fin v) (Fin b) ℝ) :
    IsLDP ε q = (IsRowStochastic q ∧ ∀ x x' y, q x y ≤ Real.exp ε * q x' y) := rfl

/-- Characterization of `IsLDP`. -/
@[simp, grind =]
theorem isLDP_iff {v b : ℕ} (ε : ℝ) (q : Matrix (Fin v) (Fin b) ℝ) :
    IsLDP ε q ↔ IsRowStochastic q ∧ ∀ x x' y, q x y ≤ Real.exp ε * q x' y := Iff.rfl

/-- For `ε ≥ 0`, `IsLDP ε q` is equivalent to `IsRowStochastic q` together with
`InformationTheory.IsPureDP (· ≠ ·) (fun x y ↦ q x y) ε`. -/
theorem isLDP_iff_isPureDP {v b : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (q : Matrix (Fin v) (Fin b) ℝ) :
    IsLDP ε q ↔ IsRowStochastic q ∧ InformationTheory.IsPureDP (· ≠ ·) (fun x y ↦ q x y) ε := by
  refine ⟨fun ⟨hr, hdp⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hpure⟩ ↦ ⟨hr, fun x x' y ↦ ?_⟩⟩
  · rw [InformationTheory.isPureDP_iff, InformationTheory.isApproxDP_iff]
    intro x x' _ S
    rw [Finset.mul_sum, add_zero]
    exact Finset.sum_le_sum fun y _ ↦ hdp x x' y
  · by_cases hxx' : x = x'
    · subst hxx'
      calc q x y = 1 * q x y := (one_mul _).symm
        _ ≤ Real.exp ε * q x y :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp hε) (hr.1 x y)
    · have h := (InformationTheory.isApproxDP_iff.mp
        (InformationTheory.isPureDP_iff.mp hpure)) hxx' ({y} : Finset (Fin b))
      simpa using h

/-- Embedding of a real vector `p : Fin b → ℝ` as a diagonal matrix `diag(p)` on `ℂ^b`. -/
def diagState {b : ℕ} (p : Fin b → ℝ) : Matrix (Fin b) (Fin b) ℂ :=
  Matrix.diagonal fun y ↦ (p y : ℂ)

/-- Definitional unfolding of `diagState`. -/
theorem diagState_def {b : ℕ} (p : Fin b → ℝ) :
    diagState p = Matrix.diagonal fun y ↦ (p y : ℂ) := rfl

/-- `diagState p` is a density matrix if and only if `p` is entrywise nonnegative and sums to
`1`. -/
theorem isDensityMatrix_diagState_iff {b : ℕ} (p : Fin b → ℝ) :
    (diagState p).IsDensityMatrix ↔ (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 := by
  simp only [diagState_def, Matrix.isDensityMatrix_iff, Matrix.posSemidef_diagonal_iff,
    Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, and_true, Matrix.trace_diagonal,
    ← Complex.ofReal_sum, ← Complex.ofReal_one, Complex.ofReal_inj]

/-- Embedding of a classical mechanism `q : Matrix (Fin v) (Fin b) ℝ` as a diagonal CQ channel
`x ↦ diag(q_x)` on `ℂ^b`. -/
def diagChannel {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) : Fin v → Matrix (Fin b) (Fin b) ℂ :=
  fun x ↦ diagState (q x)

/-- Definitional unfolding of `diagChannel`. -/
theorem diagChannel_def {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) :
    diagChannel q = fun x ↦ Matrix.diagonal fun y ↦ (q x y : ℂ) := rfl

/-- Pointwise evaluation of `diagChannel`. -/
@[simp, grind =]
theorem diagChannel_apply {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) (x : Fin v) :
    diagChannel q x = Matrix.diagonal fun y ↦ (q x y : ℂ) := rfl

/-- `diagChannel q x` equals `diagState (q x)`. -/
theorem diagChannel_eq_diagState {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) (x : Fin v) :
    diagChannel q x = diagState (q x) := rfl

/-- `diagChannel q` is a CQ channel if and only if `q` is row stochastic. -/
theorem isCQChannel_diagChannel_iff {v b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) :
    IsCQChannel (diagChannel q) ↔ IsRowStochastic q := by
  simp only [isCQChannel_iff, Matrix.isDensityMatrix_iff, diagChannel_apply,
    Matrix.posSemidef_diagonal_iff, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im,
    and_true, Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Complex.ofReal_one,
    Complex.ofReal_inj, isRowStochastic_iff, forall_and]

/-- `diagChannel q` is `ε`-QLDP if and only if `q` is `ε`-LDP. -/
theorem isQLDP_diagChannel_iff {v b : ℕ} (ε : ℝ) (q : Matrix (Fin v) (Fin b) ℝ) :
    IsQLDP ε (diagChannel q) ↔ IsLDP ε q := by
  rw [isQLDP_iff_loewner, isCQChannel_diagChannel_iff, isLDP_iff]
  refine and_congr_right fun _ ↦ ?_
  have hdiag : ∀ x x', (Real.exp ε : ℂ) • diagChannel q x' - diagChannel q x =
      Matrix.diagonal fun y ↦ ((Real.exp ε * q x' y - q x y : ℝ) : ℂ) := by
    intro x x'
    ext i j
    simp only [diagChannel_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    split_ifs <;> simp
  simp only [hdiag, Matrix.posSemidef_diagonal_iff, Complex.nonneg_iff, Complex.ofReal_re,
    Complex.ofReal_im, and_true, sub_nonneg]

end PrivacyMechanisms

end Papers.arxiv_2501_10152
