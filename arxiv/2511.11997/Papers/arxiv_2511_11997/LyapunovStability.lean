module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2511_11997.LyapunovLmiDefs
public import Papers.arxiv_2511_11997.SturmLiouvilleLifting

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov Stability, Ellipsoidal ROA Certificates, and Modal Decay

Formalizes Section 4.E (Theorem 1, LMIs (1)–(4), and Lyapunov dissipation) of
Biazetto, Fiacchini, Prieur, and de Andrade (`arXiv:2511.11997v1`) under standard Lean axioms:
sharp polyhedral ellipsoid inclusion, global truncated feedback flows and ROA invariance, and
infinite-dimensional reaction–diffusion modal $\ell^2$ stability under both bounded spillover and
unbounded Dirichlet boundary actuation.

## Main declarations & source correspondence (`main.tex`)

- LMIs (2)–(4) (lines 964--968, 1122):
  `counterexample_literal_lmi2_strict`, `counterexample_literal_lmi3_infeasible`,
  `ellipsoidSet_subset_symmetricPolytope_iff`,
  `ellipsoidSet_subset_of_literalStateConstraintLMI_of_one_le`,
  `counterexample_literal_lmi4_ellipsoid_inclusion`, `counterexample_literal_lmi4_row_index_n0`,
  `counterexample_line1122_literal_sign`, `tau_lt_one_of_coreLyapunovMatrix_negDef`.
- Theorem 1 and Lyapunov dissipation (lines 958--1098): `IsolatedController.tanhNormalizedBlock`,
  `IsolatedController.shiftedTanhNormalizedBlock`, `closedLoopField`, `closedLoopSol`,
  `hasDerivAt_closedLoopSol`, `eq_closedLoopSol_of_hasDerivAt`, `roaSet`,
  `trunc_lyapunov_roa_certificate`, and `FeedforwardController.trunc_lyapunov_roa_certificate`.
- Modal ODEs and Theorem 1 (lines 958--1126): `IsModalClosedLoopSol`,
  `exists_isModalClosedLoopSol`, `theorem_lyapunov_stability_bounded_spillover`,
  `theorem_lyapunov_stability_dirichlet_resolvent`, and `FeedforwardController` specializations.

## Formalization notes

- LMI (2) (line 964): sums over $n > n_0 + 1$ with strict inequality $< 0$;
  `counterexample_literal_lmi2_strict` exhibits $n_0 = 1, q_c = 15, \delta = 5, \alpha = 1/6$
  satisfying $-\lambda_k + q_c < -\delta$ for all $k \ge n_0$ while omitting mode $n_0$.
- LMI (3) (line 965): $\alpha\gamma\|\mathcal{R}_\beta\|^2 \tilde{R}_\nu^T\tilde{R}_\nu$
  is positive semidefinite and cannot be negative definite
  (`counterexample_literal_lmi3_infeasible`);
  in the proof (line 1122), `+ α γ ‖R_β‖² R̃_νᵀ R̃_ν < -Q_3` has the opposite sign
  (`counterexample_line1122_literal_sign`) and spillover
  $\alpha\gamma\|\mathcal{R}_\beta\|^2 u_\phi^2$ is absorbed by $Q_3$
  (`theorem_lyapunov_stability_bounded_spillover`).
- LMI (4) (lines 966, 968): writes $s_i$ instead of $s_i^2$ in entry $(1, 1)$ (refuted for
  $0 < s_i < 1$ by `counterexample_literal_lmi4_ellipsoid_inclusion`, recovered for $s_i \ge 1$ by
  `ellipsoidSet_subset_of_literalStateConstraintLMI_of_one_le`) and restricts $i = 1, \dots, n_0$
  instead of $n_z$ (`counterexample_literal_lmi4_row_index_n0`).
- Unbounded Dirichlet gain (line 1112): $\sum \beta_n^2 = \infty$ for Dirichlet actuation, whereas
  resolvent-weighted summability $\sum (\beta_n / (\lambda_n - q_c - \delta))^2 < \infty$ yields
  exponential $\ell^2$ decay (`theorem_lyapunov_stability_dirichlet_resolvent`).
-/

public section
namespace Papers.arxiv_2511_11997
open Filter Set
open scoped Matrix Topology

/-! ### 1. Polyhedral Ellipsoid Inclusion and Statement-Level Counterexamples -/

/-- Normalized loop-transformed block $\tilde{N}$ of an `IsolatedController` for $\tanh$ on
`hypercubeSet zMin zMax`. -/
noncomputable abbrev IsolatedController.tanhNormalizedBlock {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (zMin zMax : Fin n₀ → ℝ) :
    NormalizedControllerBlock n₀ nᵤ nφ :=
  loopTransformMap ic.linearBlock
    (tanhSectorLowerVec (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax))
    (tanhSectorUpperVec nφ)

/-- Equilibrium-shifted normalized loop-transformed block $\tilde{N}$ of an `IsolatedController` for
$\tanh$ with arbitrary biases on `hypercubeSet zMin zMax`, agreeing with `tanhNormalizedBlock`
when `ic.Nub = 0`, `ic.Nvb = 0`, and `ic.φ 0 = 0`. -/
noncomputable abbrev IsolatedController.shiftedTanhNormalizedBlock {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (zMin zMax : Fin n₀ → ℝ) : NormalizedControllerBlock n₀ nᵤ nφ :=
  loopTransformMap ic.linearBlock
    (shiftedTanhSectorLowerVec (ic.preAct htri 0) (ic.preActLower zMin zMax)
      (ic.preActUpper zMin zMax))
    (tanhSectorUpperVec nφ)

@[simp] theorem IsolatedController.shiftedTanhNormalizedBlock_zero {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hvb : ic.Nvb = 0) (hφ0 : ic.φ 0 = 0) (zMin zMax : Fin n₀ → ℝ) :
    ic.shiftedTanhNormalizedBlock htri zMin zMax = ic.tanhNormalizedBlock zMin zMax := by
  simp [IsolatedController.shiftedTanhNormalizedBlock, IsolatedController.tanhNormalizedBlock,
    ic.preAct_zero_eq_zero_of_nvb_zero htri hvb hφ0]

/-- The literal matrix inequality $\alpha\gamma R_\beta^2 \tilde{R}_\nu^T \tilde{R}_\nu \prec 0$ is
infeasible whenever $n_0 > 0$, $\alpha > 0$, $\gamma > 0$, and $R_\beta^2 \ge 0$. -/
theorem counterexample_literal_lmi3_infeasible {n₀ nᵤ nφ : ℕ} (hn₀ : 0 < n₀)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) {α γ RβSq : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hR : 0 ≤ RβSq) :
    ¬ (-((α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN))).PosDef := by
  intro hpd
  let v : Fin n₀ ⊕ Fin nφ → ℝ := Sum.elim (Pi.single ⟨0, hn₀⟩ (1 : ℝ)) 0
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h (Sum.inl ⟨0, hn₀⟩)
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  have hquad : star v ⬝ᵥ ((-((α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN))) *ᵥ v) =
      -(α * γ * RβSq) * dotProduct (tildeRnu tildeN *ᵥ v) (tildeRnu tildeN *ᵥ v) := by
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    ring
  have hgram_nn : 0 ≤ dotProduct (tildeRnu tildeN *ᵥ v) (tildeRnu tildeN *ᵥ v) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcoef_nn : 0 ≤ α * γ * RβSq := mul_nonneg (mul_pos hα hγ).le hR
  linarith [hpos, hquad, mul_nonneg hcoef_nn hgram_nn]

/-- Genuine-carrier counterexample for the literal statement of LMI (2) (`n₀ = 1`,
$q_c = 15$, $\delta = 5$, $\alpha = 1 / 6$, $\gamma = 1$, canonical
$\lambda_n = (n + 1/2)^2 \pi^2$): every mode $k \ge n_0$ satisfies the standing stability
assumption $-\lambda_k + q_c < -\delta$ (`main.tex` line 959) and every mode $n > n_0$ satisfies
the negative coefficient bound, yet the literal strict sum over $n > n_0$ fails at $z = e_{n_0}$
while the omitted first tail mode $n = n_0$ has strictly positive coefficient. -/
theorem counterexample_literal_lmi2_strict :
    let lamSys : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2
    let n₀ : ℕ := 1
    let qc : ℝ := 15
    let δ : ℝ := 5
    let α : ℝ := 1 / 6
    let γ : ℝ := 1
    let z : ℕ → ℝ := Pi.single n₀ 1
    (∀ k ≥ n₀, -lamSys k + qc < -δ) ∧
      (∀ k : ℕ, 2 * (-lamSys (k + n₀ + 1) + qc + δ) + 1 / α < 0) ∧
      (∀ w : ℕ → ℝ,
        Summable (fun k : ℕ ↦ (2 * (-lamSys (k + n₀ + 1) + qc + δ) + 1 / α) *
          (w (k + n₀ + 1)) ^ 2) →
        γ * (∑' k : ℕ, (2 * (-lamSys (k + n₀ + 1) + qc + δ) + 1 / α) *
          (w (k + n₀ + 1)) ^ 2) ≤ 0) ∧
      ¬ (γ * (∑' k : ℕ, (2 * (-lamSys (k + n₀ + 1) + qc + δ) + 1 / α) *
          (z (k + n₀ + 1)) ^ 2) < 0) ∧
      0 < 2 * (-lamSys n₀ + qc + δ) + 1 / α := by
  dsimp only
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lb : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi_ub : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
  have hstab : ∀ k : ℕ, 1 ≤ k → -((((k : ℝ) + 1 / 2) ^ 2) * Real.pi ^ 2) + 15 < -5 := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (9 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 := by nlinarith
    nlinarith
  have htail : ∀ k : ℕ,
      2 * (-((((k + 1 + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2) + 15 + 5) +
        1 / (1 / 6 : ℝ) < 0 := by
    intro k
    have hk : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
      have : (2 : ℕ) ≤ k + 1 + 1 := by omega
      exact_mod_cast this
    have hsq : (25 / 4 : ℝ) ≤ (((k + 1 + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have hsq' : (25 / 4 : ℝ) ≤ ((k : ℝ) + 1 + 1 + 1 / 2) ^ 2 := by push_cast at hsq; exact hsq
    norm_num; nlinarith [hsq']
  refine ⟨hstab, htail, fun w _ ↦ ?_, ?_, ?_⟩
  · rw [one_mul]
    exact tsum_nonpos fun k ↦ mul_nonpos_of_nonpos_of_nonneg (htail k).le (sq_nonneg _)
  · have hzero : ∀ k : ℕ,
        (2 * (-((((k + 1 + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2) + 15 + 5) +
          1 / (1 / 6 : ℝ)) *
          ((Pi.single (1 : ℕ) (1 : ℝ) : ℕ → ℝ) (k + 1 + 1)) ^ 2 = 0 := fun k ↦ by
      have hne : k + 1 + 1 ≠ 1 := by omega
      rw [Pi.single_eq_of_ne hne, zero_pow two_ne_zero, mul_zero]
    simp_rw [hzero]
    rw [tsum_zero, mul_zero]
    exact lt_irrefl 0
  · norm_num; nlinarith

private lemma posSemidef_fin1_iff (c : ℝ) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosSemidef ↔ 0 ≤ c := by
  refine ⟨fun h ↦ by simpa using h.diag_nonneg (i := 0), fun hc ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i; fin_cases j; simp)
    fun x ↦ ?_
  rw [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply]
  have heq : x 0 * (c * x 0) = c * (x 0) ^ 2 := by ring
  rw [heq]; exact mul_nonneg hc (sq_nonneg _)

private lemma fromBlocks_scalar_row_posSemidef_iff {n₀ : ℕ} {P : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hP : P.PosDef) (α : ℝ) (v : Fin n₀ → ℝ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ α)
      (Matrix.of fun _ k ↦ v k) (Matrix.of fun k _ ↦ v k) P).PosSemidef ↔
      dotProduct v (P⁻¹ *ᵥ v) ≤ α := by
  let _ : Invertible P := hP.isUnit.invertible
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ α
  let B : Matrix (Fin 1) (Fin n₀) ℝ := Matrix.of fun _ k ↦ v k
  have hBH : Bᴴ = Matrix.of fun k _ ↦ v k := by ext k j; rfl
  change (Matrix.fromBlocks A B (Matrix.of fun k _ ↦ v k) P).PosSemidef ↔ _
  rw [← hBH, hP.fromBlocks₂₂ A B]
  have hschur : A - B * P⁻¹ * Bᴴ = Matrix.of fun _ _ : Fin 1 ↦ α - dotProduct v (P⁻¹ *ᵥ v) := by
    ext r c; fin_cases r; fin_cases c
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [A, B, hBH, Matrix.of_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  rw [hschur, posSemidef_fin1_iff, sub_nonneg]

/-- Sharp equivalence between $\mathcal{E}(P) \subseteq \{Z \mid -s \le S Z \le s\}$ ($P \succ 0$,
$s \ge 0$) and positive semidefiniteness of `stateConstraintLMI P S s i` for all $i$. -/
theorem ellipsoidSet_subset_symmetricPolytope_iff {n_z n₀ : ℕ}
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i) :
    ellipsoidSet P ⊆ symmetricPolytope S s ↔
      ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  have hPsymm : Pᵀ = P := hP.isHermitian.eq
  have hPPinv : ∀ v : Fin n₀ → ℝ, P *ᵥ (P⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]
  refine ⟨fun hsub i ↦ ?_, fun hlmi Z hZ ↦ ?_⟩
  · rw [stateConstraintLMI_def, fromBlocks_scalar_row_posSemidef_iff hP]
    set σ : ℝ := dotProduct (S i) (P⁻¹ *ᵥ S i)
    have hσ_nn : 0 ≤ σ := by
      simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg (S i)
    rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
    · rw [← hσ0]; exact sq_nonneg (s i)
    · have hsqrt_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ_pos
      have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ_pos.le
      let Z : Fin n₀ → ℝ := (1 / Real.sqrt σ) • (P⁻¹ *ᵥ S i)
      have hZ_ell : Z ∈ ellipsoidSet P := by
        rw [mem_ellipsoidSet_iff]; dsimp only [Z]
        rw [Matrix.mulVec_smul, hPPinv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm (P⁻¹ *ᵥ S i) (S i)]
        change 1 / Real.sqrt σ * (1 / Real.sqrt σ * σ) ≤ 1
        field_simp [hsqrt_pos.ne']; linarith [hsq]
      have hZ_poly := (mem_symmetricPolytope_iff.mp (hsub hZ_ell) i).2
      have hSZ : (S *ᵥ Z) i = Real.sqrt σ := by
        dsimp only [Z]; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec]
        change 1 / Real.sqrt σ * σ = Real.sqrt σ
        field_simp [hsqrt_pos.ne']; linarith [hsq]
      rw [hSZ] at hZ_poly
      exact (Real.sq_sqrt hσ_pos.le).symm.trans_le (pow_le_pow_left₀ hsqrt_pos.le hZ_poly 2)
  · rw [mem_ellipsoidSet_iff] at hZ
    rw [mem_symmetricPolytope_iff]; intro i
    have hi : dotProduct (S i) (P⁻¹ *ᵥ S i) ≤ (s i) ^ 2 := by
      have h := hlmi i; rwa [stateConstraintLMI_def, fromBlocks_scalar_row_posSemidef_iff hP] at h
    have hcs := hP.star_dotProduct_mulVec_mul_le (P⁻¹ *ᵥ S i) Z
    simp only [star_trivial] at hcs
    have hlhs : dotProduct (P⁻¹ *ᵥ S i) (P *ᵥ Z) = (S *ᵥ Z) i := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm, hPPinv, Matrix.mulVec]
    have hrhs1 : dotProduct (P⁻¹ *ᵥ S i) (P *ᵥ (P⁻¹ *ᵥ S i)) = dotProduct (S i) (P⁻¹ *ᵥ S i) := by
      rw [hPPinv, dotProduct_comm]
    rw [hlhs, hrhs1] at hcs
    have hZ_nn : 0 ≤ dotProduct Z (P *ᵥ Z) := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg Z
    have hsq_le : ((S *ᵥ Z) i) ^ 2 ≤ (s i) ^ 2 :=
      (sq _).trans_le (hcs.trans ((mul_le_mul hi hZ hZ_nn (sq_nonneg _)).trans_eq (mul_one _)))
    exact abs_le_of_sq_le_sq' hsq_le (hs i)

/-- When $s_i \ge 1$ for all $i$, `literalStateConstraintLMI` implies `stateConstraintLMI` and
$\mathcal{E}(P) \subseteq \mathcal{Z}$. -/
theorem ellipsoidSet_subset_of_literalStateConstraintLMI_of_one_le {n_z n₀ : ℕ}
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 1 ≤ s i)
    (hlit : ∀ i : Fin n_z, (literalStateConstraintLMI P S s i).PosSemidef) :
    (∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef) ∧
      ellipsoidSet P ⊆ symmetricPolytope S s := by
  have hrep : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef := fun i ↦ by
    have hi := hlit i
    rw [literalStateConstraintLMI_def, fromBlocks_scalar_row_posSemidef_iff hP] at hi
    rw [stateConstraintLMI_def, fromBlocks_scalar_row_posSemidef_iff hP]
    exact hi.trans (by nlinarith [hs i])
  exact ⟨hrep, (ellipsoidSet_subset_symmetricPolytope_iff hP S
    fun i ↦ zero_le_one.trans (hs i)).mpr hrep⟩

/-- Genuine-carrier counterexample ($n_0 = n_z = n_u = n_\phi = 1$) showing that when $0 < s_0 < 1$,
$P \succ 0$, strict negativity of `coreLyapunovMatrix` for a zero-bias $\tanh$ controller, and
`literalStateConstraintLMI` $\succeq 0$ do not imply $\mathcal{E}(P) \subseteq \mathcal{Z}$: at
$P = 4 I_1$, $S = I_1$, $s_0 = 1/4$, $Z_0 = 1/2 \in \mathcal{E}(P) \setminus \mathcal{Z}$. -/
theorem counterexample_literal_lmi4_ellipsoid_inclusion :
    let P : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let s : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let A : Matrix (Fin 1) (Fin 1) ℝ := (-10 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ic : IsolatedController 1 1 1 := ⟨0, 0, 0, 0, 0, 0, Real.tanh⟩
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let Z₀ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    IsStrictLowerTriangular ic.Nvw ∧
      symmetricPolytope S s = hypercubeSet (-s) s ∧
      P.PosDef ∧
      (∀ i : Fin 1, (literalStateConstraintLMI P S s i).PosSemidef) ∧
      (-coreLyapunovMatrix A B P lam 1 (1 / 2) (ic.tanhNormalizedBlock (-s) s)).PosDef ∧
      Z₀ ∈ ellipsoidSet P ∧
      Z₀ ∉ symmetricPolytope S s := by
  dsimp only
  set P : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
  set s : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  set ic : IsolatedController 1 1 1 := ⟨0, 0, 0, 0, 0, 0, Real.tanh⟩
  have htri : IsStrictLowerTriangular ic.Nvw := isStrictLowerTriangular_iff.mpr fun _ _ _ ↦ rfl
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hPinv : P⁻¹ = ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have hmul : P * ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [P]
    have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
    calc
      P⁻¹ = P⁻¹ * (P * ((1 / 4 : ℝ) • 1)) := by rw [hmul, Matrix.mul_one]
      _ = (P⁻¹ * P) * ((1 / 4 : ℝ) • 1) := (Matrix.mul_assoc _ _ _).symm
      _ = (1 / 4 : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
  refine ⟨htri, symmetricPolytope_one_eq_hypercubeSet s, hP, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    rw [literalStateConstraintLMI_def, fromBlocks_scalar_row_posSemidef_iff hP, hPinv]
    simp [s, dotProduct, Matrix.mulVec, Matrix.one_apply]
  · have htilde : ic.tanhNormalizedBlock (-s) s = ⟨0, 0, 0, 0⟩ := by
      ext <;> simp [IsolatedController.tanhNormalizedBlock, loopTransformMap_def, ic,
        IsolatedController.linearBlock_def]
    rw [htilde]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg]
      exact congrArg Neg.neg
        ((isSymm_coreLyapunovMatrix hP.isHermitian.isSymm (fun _ ↦ 1) 1 (1 / 2) _).eq)
    · rw [star_trivial, coreLyapunovMatrix_eq_fromBlocks, Matrix.neg_mulVec, dotProduct_neg,
        ← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [P, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.transpose_zero, add_zero, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.mulVec_diagonal, dotProduct,
        Fin.sum_univ_one, Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]
      have hne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
        by_contra hboth; push Not at hboth; apply hx; ext k
        rcases k with i | i <;> fin_cases i <;> simp [hboth.1, hboth.2]
      rcases hne with h1 | h2
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x (Sum.inr 0))]
      · nlinarith [sq_nonneg (x (Sum.inl 0)), sq_pos_of_ne_zero h2]
  · rw [mem_ellipsoidSet_iff]; simp [P, dotProduct, Matrix.mulVec]; norm_num
  · rw [mem_symmetricPolytope_iff]; intro hmem; have h0 := (hmem 0).2
    simp [s, Matrix.mulVec, dotProduct] at h0; norm_num at h0

/-- Genuine-carrier counterexample ($n_0 = 1$, $n_z = 2$, $P = I_1$, $S = [1; 3]^T$,
$s = [2, 2]^T$) refuting the literal row range $i = 1, \dots, n_0$ (`main.tex` line 968) on
LMI (4): row $0 < n_0$ satisfies both `literalStateConstraintLMI` and
`stateConstraintLMI`, $P \succ 0$, and `-coreLyapunovMatrix` is positive definite, yet row
$1 \ge n_0$ fails `stateConstraintLMI` and $Z_0 = [1] \in \mathcal{E}(P) \setminus \mathcal{Z}$. -/
theorem counterexample_literal_lmi4_row_index_n0 :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 2) (Fin 1) ℝ := !![1; 3]
    let s : Fin 2 → ℝ := ![2, 2]
    let A : Matrix (Fin 1) (Fin 1) ℝ := (-10 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ic : IsolatedController 1 1 1 := ⟨0, 0, 0, 0, 0, 0, Real.tanh⟩
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let Z₀ : Fin 1 → ℝ := fun _ ↦ 1
    IsStrictLowerTriangular ic.Nvw ∧
      P.PosDef ∧
      (-coreLyapunovMatrix A B P lam 1 (1 / 2)
        (ic.tanhNormalizedBlock (fun _ ↦ -1) (fun _ ↦ 1))).PosDef ∧
      (∀ i : Fin 1,
        (literalStateConstraintLMI P S s ⟨i.val, by omega⟩).PosSemidef ∧
          (stateConstraintLMI P S s ⟨i.val, by omega⟩).PosSemidef) ∧
      ¬ (stateConstraintLMI P S s 1).PosSemidef ∧
      Z₀ ∈ ellipsoidSet P ∧
      Z₀ ∉ symmetricPolytope S s := by
  dsimp only
  set P : Matrix (Fin 1) (Fin 1) ℝ := 1
  set S : Matrix (Fin 2) (Fin 1) ℝ := !![1; 3]
  set s : Fin 2 → ℝ := ![2, 2]
  set ic : IsolatedController 1 1 1 := ⟨0, 0, 0, 0, 0, 0, Real.tanh⟩
  have htri : IsStrictLowerTriangular ic.Nvw := isStrictLowerTriangular_iff.mpr fun _ _ _ ↦ rfl
  have hP : P.PosDef := Matrix.PosDef.one
  have hPinv : P⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := inv_one
  refine ⟨htri, hP, ?_, ?_, ?_, ?_, ?_⟩
  · have htilde : ic.tanhNormalizedBlock (fun _ ↦ -1) (fun _ ↦ 1) = ⟨0, 0, 0, 0⟩ := by
      ext <;> simp [IsolatedController.tanhNormalizedBlock, loopTransformMap_def, ic,
        IsolatedController.linearBlock_def]
    rw [htilde]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg]
      exact congrArg Neg.neg
        ((isSymm_coreLyapunovMatrix hP.isHermitian.isSymm (fun _ ↦ 1) 1 (1 / 2) _).eq)
    · rw [star_trivial, coreLyapunovMatrix_eq_fromBlocks, Matrix.neg_mulVec, dotProduct_neg,
        ← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [P, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.transpose_zero, add_zero, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.mulVec_diagonal, dotProduct,
        Fin.sum_univ_one, Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]
      have hne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
        by_contra hboth; push Not at hboth; apply hx; ext k
        rcases k with i | i <;> fin_cases i <;> simp [hboth.1, hboth.2]
      rcases hne with h1 | h2
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x (Sum.inr 0))]
      · nlinarith [sq_nonneg (x (Sum.inl 0)), sq_pos_of_ne_zero h2]
  · intro i; fin_cases i
    rw [literalStateConstraintLMI_def, stateConstraintLMI_def,
      fromBlocks_scalar_row_posSemidef_iff hP, fromBlocks_scalar_row_posSemidef_iff hP, hPinv]
    simp [S, s, dotProduct, Matrix.mulVec]
  · rw [stateConstraintLMI_def, fromBlocks_scalar_row_posSemidef_iff hP, hPinv]
    simp [S, s, dotProduct, Matrix.mulVec]; norm_num
  · rw [mem_ellipsoidSet_iff]; simp [P, dotProduct, Matrix.mulVec]
  · rw [mem_symmetricPolytope_iff]; intro hmem; have h1 := (hmem 1).2
    simp [S, s, Matrix.mulVec, dotProduct] at h1; norm_num at h1

/-- General refutation of the literal inequality
$\alpha\gamma\|\mathcal{R}_\beta\|^2 \tilde{R}_\nu^T\tilde{R}_\nu \prec -Q_3$ (`main.tex` line
1122): whenever $n_0 > 0$, $P \succ 0$, $\tau > 0$, $\alpha > 0$, $\gamma > 0$, $R_\beta^2 \ge 0$,
and $\lambda \in \mathbb{R}^{n_\phi}$, evaluating
$-(Q_3 + \alpha\gamma R_\beta^2 \tilde{R}_\nu^T\tilde{R}_\nu)$ at `Sum.inl e₀` is strictly
negative, so it is neither positive semidefinite nor positive definite. -/
theorem counterexample_line1122_literal_sign {n₀ nᵤ nφ : ℕ} (hn₀ : 0 < n₀)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef) (lam : Fin nφ → ℝ)
    {τ α γ RβSq : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hγ : 0 < γ) (hR : 0 ≤ RβSq)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    ¬ (-(lyapunovQ3 P lam τ +
      (α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN))).PosSemidef ∧
    ¬ (-(lyapunovQ3 P lam τ +
      (α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN))).PosDef := by
  let e₀ : Fin n₀ → ℝ := Pi.single ⟨0, hn₀⟩ (1 : ℝ)
  let v : Fin n₀ ⊕ Fin nφ → ℝ := Sum.elim e₀ 0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h ⟨0, hn₀⟩
  have hQ3_pos : 0 < dotProduct v (lyapunovQ3 P lam τ *ᵥ v) := by
    dsimp only [v]
    rw [lyapunovQ3_quadForm_eq]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact mul_pos hτ (by simpa only [star_trivial] using hP.dotProduct_mulVec_pos he₀_ne)
  have hGram_nn : 0 ≤ dotProduct v
      (((α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN)) *ᵥ v) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact mul_nonneg (mul_nonneg (mul_pos hα hγ).le hR)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hnot_psd : ¬ (-(lyapunovQ3 P lam τ +
      (α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN))).PosSemidef := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add] at hnn
    linarith [hQ3_pos, hGram_nn, hnn]
  exact ⟨hnot_psd, fun hpd ↦ hnot_psd hpd.posSemidef⟩

/-- Whenever $n_\phi > 0$, $N_{\nu\omega}$ is strictly lower triangular, and $\lambda \ge 0$, strict
negative definiteness of `coreLyapunovMatrix` forces $\lambda_{n_\phi - 1} > 0$ and $\tau < 1$. -/
theorem tau_lt_one_of_coreLyapunovMatrix_negDef {n₀ nᵤ nφ : ℕ} (hnφ : 0 < nφ)
    {A : Matrix (Fin n₀) (Fin n₀) ℝ} {B : Matrix (Fin n₀) (Fin nᵤ) ℝ}
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} {lam : Fin nφ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ τ : ℝ} {N : LinearIsolatedBlock n₀ nᵤ nφ} (htri : IsStrictLowerTriangular N.Nvw)
    {mφ rφ : Fin nφ → ℝ}
    (hlmi1 : (-coreLyapunovMatrix A B P lam δ τ (loopTransformMap N mφ rφ)).PosDef) :
    0 < lam ⟨nφ - 1, Nat.sub_lt hnφ zero_lt_one⟩ ∧ τ < 1 := by
  let last : Fin nφ := ⟨nφ - 1, Nat.sub_lt hnφ zero_lt_one⟩
  let e : Fin nφ → ℝ := Pi.single last 1
  let v : Fin n₀ ⊕ Fin nφ → ℝ := Sum.elim 0 e
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v, e] using congrFun h (Sum.inr last)
  have hrad : sectorRadius mφ rφ *ᵥ e = ((rφ last - mφ last) / 2) • e := by
    ext j; rw [sectorRadius_mulVec_apply]
    by_cases hj : j = last <;> simp [e, hj]
  have hcol_zero : (N.Nvw * sectorRadius mφ rφ) *ᵥ e = 0 := by
    rw [← Matrix.mulVec_mulVec, hrad, Matrix.mulVec_smul]
    ext i; simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single last (fun j _ hj ↦ by simp [e, hj]) (by simp)]
    simp [e, isStrictLowerTriangular_iff.mp htri i last (Nat.le_sub_one_of_lt i.2)]
  have hnvx_zero : (loopTransformMap N mφ rφ).tildeNvx *ᵥ e = 0 := by
    rw [loopTransformMap_tildeNvx, ← Matrix.mulVec_mulVec, hcol_zero, Matrix.mulVec_zero]
  have hpos := hlmi1.dotProduct_mulVec_pos hv_ne
  rw [star_trivial, coreLyapunovMatrix_eq_fromBlocks, Matrix.neg_mulVec, dotProduct_neg] at hpos
  dsimp only [v] at hpos
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim] at hpos
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, zero_dotProduct,
    zero_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    hnvx_zero, dotProduct_smul, smul_eq_mul] at hpos
  have hdiag : dotProduct e (Matrix.diagonal lam *ᵥ e) = lam last := by
    rw [dotProduct, Finset.sum_eq_single last (fun j _ hj ↦ by simp [e, hj]) (by simp),
      Matrix.mulVec_diagonal]
    simp [e]
  rw [hdiag] at hpos
  have hprod : 0 < (1 - τ) * lam last := by linarith
  have hlam_pos : 0 < lam last := (eq_or_lt_of_le (hlam last)).resolve_left fun h0 ↦ by
    rw [← h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
  exact ⟨hlam_pos, by nlinarith⟩

/-! ### 2. Closed-Loop Truncated Flow $\mathcal{G}(t; Z_0)$, Invariance, and ROA Certificate -/

/-- Closed-loop truncated vector field $Z \mapsto A Z + B u_\phi(Z)$ of the $n_0$-mode system. -/
noncomputable def closedLoopField {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (Z : Fin n₀ → ℝ) : Fin n₀ → ℝ :=
  A *ᵥ Z + B *ᵥ ic.eval htri Z

theorem closedLoopField_def {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw) :
    closedLoopField A B ic htri = fun Z ↦ A *ᵥ Z + B *ᵥ ic.eval htri Z := by rfl

@[simp, grind =] theorem closedLoopField_apply {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (Z : Fin n₀ → ℝ) :
    closedLoopField A B ic htri Z = A *ᵥ Z + B *ᵥ ic.eval htri Z := by rfl

private lemma exists_lipschitzWith_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ∃ K : NNReal, LipschitzWith K (fun x : Fin q → ℝ ↦ M *ᵥ x) := by
  let C : NNReal := ⟨∑ i : Fin p, ∑ j : Fin q, |M i j|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff
    (mul_nonneg C.coe_nonneg dist_nonneg)).mpr fun i ↦ ?_⟩
  have hsub : (M *ᵥ x) i - (M *ᵥ y) i = ∑ j : Fin q, M i j * (x j - y j) := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow : |(M *ᵥ x) i - (M *ᵥ y) i| ≤ (∑ j : Fin q, |M i j|) * dist x y := by
    rw [hsub, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist x y j)
      (abs_nonneg _)
  rw [Real.dist_eq]
  exact hrow.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun r : Fin p ↦ ∑ j, |M r j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) dist_nonneg)

/-- Global Lipschitz continuity of `closedLoopField` whenever $\varphi$ is Lipschitz. -/
theorem exists_lipschitzWith_closedLoopField {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    {Kφ : NNReal} (hφ : LipschitzWith Kφ ic.φ) :
    ∃ K : NNReal, LipschitzWith K (closedLoopField A B ic htri) := by
  obtain ⟨KA, hKA⟩ := exists_lipschitzWith_mulVec A
  obtain ⟨KB, hKB⟩ := exists_lipschitzWith_mulVec B
  obtain ⟨Ku, hKu⟩ := ic.exists_lipschitzWith_eval htri hφ
  exact ⟨KA + KB * Ku, hKA.add (hKB.comp hKu)⟩

/-- Global-in-time feedback trajectory $\mathcal{G}(t; Z_0)$ of $\dot Z = A Z + B u_\phi(Z)$
starting from $Z(0) = Z_0$. -/
noncomputable def closedLoopSol {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (Z₀ : Fin n₀ → ℝ) (t : ℝ) : Fin n₀ → ℝ :=
  ODE.nonautFlowGlobal (fun _ ↦ closedLoopField A B ic htri) 0 Z₀ t

theorem closedLoopSol_def {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (Z₀ : Fin n₀ → ℝ) :
    closedLoopSol A B ic htri Z₀ =
      ODE.nonautFlowGlobal (fun _ ↦ closedLoopField A B ic htri) 0 Z₀ := by rfl

@[simp, grind =] theorem closedLoopSol_zero {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (Z₀ : Fin n₀ → ℝ) :
    closedLoopSol A B ic htri Z₀ 0 = Z₀ :=
  ODE.nonautFlowGlobal_init _ 0 Z₀

/-- Differentiability of `closedLoopSol` on all of $\mathbb{R}$ when $\varphi$ is Lipschitz. -/
theorem hasDerivAt_closedLoopSol {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    {Kφ : NNReal} (hφ : LipschitzWith Kφ ic.φ) (Z₀ : Fin n₀ → ℝ) (t : ℝ) :
    HasDerivAt (closedLoopSol A B ic htri Z₀)
      (closedLoopField A B ic htri (closedLoopSol A B ic htri Z₀ t)) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_closedLoopField A B ic htri hφ
  exact ODE.hasDerivAt_nonautFlowGlobal (F := fun _ ↦ closedLoopField A B ic htri)
    (hK.continuous.comp continuous_snd)
    (fun _ x y ↦ by simpa only [dist_eq_norm] using hK.dist_le_mul x y) 0 Z₀ t

/-- Global uniqueness of `closedLoopSol` on $\mathbb{R}$ for Lipschitz $\varphi$. -/
theorem eq_closedLoopSol_of_hasDerivAt {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    {Kφ : NNReal} (hφ : LipschitzWith Kφ ic.φ) {Z₀ : Fin n₀ → ℝ} {Z : ℝ → Fin n₀ → ℝ}
    (hZ0 : Z 0 = Z₀)
    (hZ : ∀ t : ℝ, HasDerivAt Z (closedLoopField A B ic htri (Z t)) t) (t : ℝ) :
    Z t = closedLoopSol A B ic htri Z₀ t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_closedLoopField A B ic htri hφ
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt (F := fun _ ↦ closedLoopField A B ic htri)
    (hK.continuous.comp continuous_snd)
    (fun _ x y ↦ by simpa only [dist_eq_norm] using hK.dist_le_mul x y) hZ0 hZ t

/-- Region of attraction $\mathcal{R} = \{Z_0 \in \mathcal{Z} \mid \lim_{t \to \infty}
\mathcal{G}(t; Z_0) = 0\}$ inside the polyhedral state constraint set $\mathcal{Z}$. -/
def roaSet {n_z n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) : Set (Fin n₀ → ℝ) :=
  {Z₀ ∈ symmetricPolytope S s |
    Filter.Tendsto (closedLoopSol A B ic htri Z₀) Filter.atTop (nhds 0)}

theorem roaSet_def {n_z n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) :
    roaSet A B ic htri S s =
      {Z₀ ∈ symmetricPolytope S s |
        Filter.Tendsto (closedLoopSol A B ic htri Z₀) Filter.atTop (nhds 0)} := by rfl

@[simp, grind =] theorem mem_roaSet_iff {n_z n₀ nᵤ nφ : ℕ}
    {A : Matrix (Fin n₀) (Fin n₀) ℝ} {B : Matrix (Fin n₀) (Fin nᵤ) ℝ}
    {ic : IsolatedController n₀ nᵤ nφ} {htri : IsStrictLowerTriangular ic.Nvw}
    {S : Matrix (Fin n_z) (Fin n₀) ℝ} {s : Fin n_z → ℝ} {Z₀ : Fin n₀ → ℝ} :
    Z₀ ∈ roaSet A B ic htri S s ↔
      Z₀ ∈ symmetricPolytope S s ∧
        Filter.Tendsto (closedLoopSol A B ic htri Z₀) Filter.atTop (nhds 0) := by rfl

private lemma hasDerivWithinAt_quadForm {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    {Z : ℝ → Fin n₀ → ℝ} {w : Fin n₀ → ℝ} {s : Set ℝ} {t : ℝ}
    (hZ : HasDerivWithinAt Z w s t) :
    HasDerivWithinAt (fun r ↦ dotProduct (Z r) (P *ᵥ Z r))
      (dotProduct w (P *ᵥ Z t) + dotProduct (Z t) (P *ᵥ w)) s t := by
  have hZi : ∀ i : Fin n₀, HasDerivWithinAt (fun r ↦ Z r i) (w i) s t :=
    hasDerivWithinAt_pi.mp hZ
  have hPZ : ∀ i : Fin n₀, HasDerivWithinAt (fun r ↦ (P *ᵥ Z r) i) ((P *ᵥ w) i) s t := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivWithinAt.fun_sum fun j _ ↦ (hZi j).const_mul (P i j)
  have hsum : HasDerivWithinAt (fun r ↦ ∑ i : Fin n₀, Z r i * (P *ᵥ Z r) i)
      (∑ i : Fin n₀, (w i * (P *ᵥ Z t) i + Z t i * (P *ᵥ w) i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hZi i).mul (hPZ i)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

private lemma le_exp_neg_mul_of_hasDerivWithinAt_le {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t ∧ f' t + c * f t ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    f t ≤ Real.exp (-(c * t)) * f 0 := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (c * r) * f r
  have hg : ∀ r ≥ 0, HasDerivWithinAt g (Real.exp (c * r) * (f' r + c * f r)) (Ici 0) r :=
    fun r hr ↦ by
    have hexp : HasDerivWithinAt (fun q ↦ Real.exp (c * q)) (Real.exp (c * r) * c) (Ici 0) r := by
      simpa only [mul_one] using (((hasDerivAt_id' r).const_mul c).exp).hasDerivWithinAt
    exact (hexp.mul (hf r hr).1).congr_deriv (by ring)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun r hr ↦ (hg r hr).continuousWithinAt)
    (fun r hr ↦ by
      rw [interior_Ici] at hr
      exact ((hg r hr.le).hasDerivAt (Ici_mem_nhds hr)).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [interior_Ici] at hr
      rw [((hg r hr.le).hasDerivAt (Ici_mem_nhds hr)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hf r hr.le).2)
    (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only [g] at hanti
  rw [mul_zero, Real.exp_zero, one_mul] at hanti
  have hmul := mul_le_mul_of_nonneg_left hanti (Real.exp_nonneg (-(c * t)))
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul

private lemma exists_norm_sq_le_quadForm {n₀ : ℕ} {P : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hP : P.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Fin n₀ → ℝ, ‖v‖ ^ 2 ≤ C * dotProduct v (P *ᵥ v) := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  let C : ℝ := (∑ j : Fin n₀, P⁻¹ j j) + 1
  have hdiag_nn : ∀ j : Fin n₀, 0 ≤ P⁻¹ j j := fun j ↦ (hP.inv.diag_pos (i := j)).le
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ j : Fin n₀, P⁻¹ j j := Finset.sum_nonneg fun j _ ↦ hdiag_nn j
    linarith
  refine ⟨C, hC_pos, fun v ↦ ?_⟩
  have hv_nn : 0 ≤ dotProduct v (P *ᵥ v) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v
  have hcoord : ∀ j : Fin n₀, |v j| ≤ Real.sqrt (C * dotProduct v (P *ᵥ v)) := fun j ↦ by
    have hcs := hP.inv.star_dotProduct_mulVec_mul_le (Pi.single j 1) (P *ᵥ v)
    simp only [star_trivial] at hcs
    have h1 : dotProduct (Pi.single j 1) (P⁻¹ *ᵥ (P *ᵥ v)) = v j := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]; simp
    have h2 : dotProduct (Pi.single j 1) (P⁻¹ *ᵥ Pi.single j 1) = P⁻¹ j j := by
      rw [dotProduct, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
        Matrix.mulVec, dotProduct, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    have h3 : dotProduct (P *ᵥ v) (P⁻¹ *ᵥ (P *ᵥ v)) = dotProduct v (P *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec, dotProduct_comm]
    rw [h1, h2, h3] at hcs
    have hj_le : P⁻¹ j j ≤ C := by
      have hle := Finset.single_le_sum (fun k _ ↦ hdiag_nn k) (Finset.mem_univ j); linarith
    exact Real.abs_le_sqrt
      ((sq (v j)).trans_le (hcs.trans (mul_le_mul_of_nonneg_right hj_le hv_nn)))
  have hnorm : ‖v‖ ≤ Real.sqrt (C * dotProduct v (P *ᵥ v)) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ by
      simpa only [Real.norm_eq_abs] using hcoord j
  exact (pow_le_pow_left₀ (norm_nonneg v) hnorm 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hC_pos.le hv_nn))

private lemma tendsto_const_mul_exp_neg_atTop (C : ℝ) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-r * t)) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -r * t) Filter.atTop Filter.atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C

private lemma pointwise_lyapunov_dissipation {n_z n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hφ : ic.φ = Real.tanh)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : ic.eval htri 0 = 0)
    (P : Matrix (Fin n₀) (Fin n₀) ℝ) {lam : Fin nφ → ℝ} (hlam : ∀ i, 0 ≤ lam i) (δ τ : ℝ)
    (hlmi1 : (-coreLyapunovMatrix A B P lam δ τ
      (ic.shiftedTanhNormalizedBlock htri zMin zMax)).PosDef)
    {Z : Fin n₀ → ℝ} (hZ_poly : Z ∈ symmetricPolytope S s) :
    let νStar := ic.preAct htri 0
    let mφ := shiftedTanhSectorLowerVec νStar (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax)
    let rφ := tanhSectorUpperVec nφ
    let tildeN := ic.shiftedTanhNormalizedBlock htri zMin zMax
    let x := shiftedNormalizedVecAct ic.φ νStar mφ rφ (ic.preAct htri Z)
    ic.eval htri Z = tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x ∧
      (dotProduct (closedLoopField A B ic htri Z) (P *ᵥ Z) +
        dotProduct Z (P *ᵥ closedLoopField A B ic htri Z)) +
        2 * δ * dotProduct Z (P *ᵥ Z) +
        dotProduct (Sum.elim Z x) (lyapunovQ3 P lam τ *ᵥ Sum.elim Z x) ≤ 0 := by
  dsimp only
  set νStar := ic.preAct htri 0
  set mφ := shiftedTanhSectorLowerVec νStar (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax)
  set rφ := tanhSectorUpperVec nφ
  set tildeN := ic.shiftedTanhNormalizedBlock htri zMin zMax
  set Δν := ic.preAct htri Z - νStar
  set x := shiftedNormalizedVecAct ic.φ νStar mφ rφ (ic.preAct htri Z)
  obtain ⟨hu, hΔν, -, hQ2_all⟩ := ic.loopTransform_eval_and_sector htri hφ h0 heq0 (hBox hZ_poly)
  have hQ2 : 0 ≤ dotProduct (Sum.elim Δν x) (normalizedSectorMatrix lam *ᵥ Sum.elim Δν x) :=
    hQ2_all lam hlam
  have hcore_le :
      dotProduct (Sum.elim Z x) (coreLyapunovMatrix A B P lam δ τ tildeN *ᵥ Sum.elim Z x) ≤ 0 := by
    have hnn := hlmi1.posSemidef.dotProduct_mulVec_nonneg (Sum.elim Z x)
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hnn; linarith
  have hquad := coreLyapunovMatrix_quadForm_eq A B P lam δ τ tildeN Z x
  dsimp only at hquad
  rw [← hu, ← hΔν, ← lyapunovQ3_quadForm_eq P lam τ Z x,
    lyapunovQ1Star_quadForm_eq, lyapunovQ1_quadForm_eq] at hquad
  exact ⟨hu, by rw [closedLoopField_apply]; linarith [hcore_le, hquad, hQ2]⟩

/-- **Truncated Lyapunov exponential stability and ROA inclusion certificate**: for any `tanh`
controller with arbitrary biases satisfying `ic.eval htri 0 = 0` and
`0 ∈ hypercubeSet zMin zMax`, if `coreLyapunovMatrix` (with `shiftedTanhNormalizedBlock`) is
strictly negative definite and `stateConstraintLMI` is positive semidefinite, then
$\mathcal{E}(P) \subseteq \mathcal{Z}$ is forward-invariant, $Z(t)^T P Z(t)$ decays at rate
$2\delta + \tau$, $\|Z(t)\|$ and $\|u_\phi(Z(t))\|$ decay at rate $\delta$, and
$\mathcal{E}(P) \subseteq \mathcal{R}$. -/
theorem trunc_lyapunov_roa_certificate {n_z n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hφ : ic.φ = Real.tanh)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : ic.eval htri 0 = 0)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nφ → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hlmi1 :
      (-coreLyapunovMatrix A B P lam δ τ (ic.shiftedTanhNormalizedBlock htri zMin zMax)).PosDef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef) :
    ellipsoidSet P ⊆ symmetricPolytope S s ∧
      (∀ Z : ℝ → Fin n₀ → ℝ, Z 0 ∈ ellipsoidSet P →
        (∀ t ≥ 0, HasDerivWithinAt Z (closedLoopField A B ic htri (Z t)) (Ici 0) t) →
        (∀ t ≥ 0, Z t ∈ ellipsoidSet P ∧ Z t ∈ symmetricPolytope S s) ∧
        (∀ t ≥ 0, dotProduct (Z t) (P *ᵥ Z t) ≤
          Real.exp (-(2 * δ + τ) * t) * dotProduct (Z 0) (P *ᵥ Z 0)) ∧
        Filter.Tendsto Z Filter.atTop (nhds 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
          ‖Z t‖ ≤ C * Real.exp (-δ * t) ∧ ‖ic.eval htri (Z t)‖ ≤ C * Real.exp (-δ * t)) ∧
      ellipsoidSet P ⊆ roaSet A B ic htri S s := by
  have hEllSub : ellipsoidSet P ⊆ symmetricPolytope S s :=
    (ellipsoidSet_subset_symmetricPolytope_iff hP S hs).mpr hlmi4
  have htraj : ∀ Z : ℝ → Fin n₀ → ℝ, Z 0 ∈ ellipsoidSet P →
      (∀ t ≥ 0, HasDerivWithinAt Z (closedLoopField A B ic htri (Z t)) (Ici 0) t) →
      (∀ t ≥ 0, Z t ∈ ellipsoidSet P ∧ Z t ∈ symmetricPolytope S s) ∧
      (∀ t ≥ 0, dotProduct (Z t) (P *ᵥ Z t) ≤
        Real.exp (-(2 * δ + τ) * t) * dotProduct (Z 0) (P *ᵥ Z 0)) ∧
      Filter.Tendsto Z Filter.atTop (nhds 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
        ‖Z t‖ ≤ C * Real.exp (-δ * t) ∧ ‖ic.eval htri (Z t)‖ ≤ C * Real.exp (-δ * t) := by
    intro Z hZ0 hZderiv
    let V₁ : ℝ → ℝ := fun t ↦ dotProduct (Z t) (P *ᵥ Z t)
    let V₁' : ℝ → ℝ := fun t ↦ dotProduct (closedLoopField A B ic htri (Z t)) (P *ᵥ Z t) +
      dotProduct (Z t) (P *ᵥ closedLoopField A B ic htri (Z t))
    have hVderiv : ∀ t ≥ 0, HasDerivWithinAt V₁ (V₁' t) (Ici 0) t :=
      fun t ht ↦ hasDerivWithinAt_quadForm P (hZderiv t ht)
    have hdiss : ∀ t ≥ 0, Z t ∈ symmetricPolytope S s → V₁' t + (2 * δ + τ) * V₁ t ≤ 0 :=
      fun t _ hZpoly ↦ by
        obtain ⟨-, hineq⟩ := pointwise_lyapunov_dissipation A B ic htri hφ S s zMin zMax
          hBox h0 heq0 P hlam δ τ hlmi1 hZpoly
        rw [lyapunovQ3_quadForm_eq] at hineq
        have hlam_sum : 0 ≤ τ * ∑ i : Fin nφ, lam i *
            (shiftedNormalizedVecAct ic.φ (ic.preAct htri 0)
              (shiftedTanhSectorLowerVec (ic.preAct htri 0)
                (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax))
              (tanhSectorUpperVec nφ) (ic.preAct htri (Z t)) i) ^ 2 :=
          mul_nonneg hτ.le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg _))
        dsimp only [V₁, V₁']; linarith
    have hinv : ∀ t ≥ 0, V₁ t ≤ 1 := by
      intro T hT; by_contra hgt; push Not at hgt
      let Bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ 1 < V₁ t}
      have hBad_ne : Bad.Nonempty := ⟨T, hT, hgt⟩
      have hBad_bdd : BddBelow Bad := ⟨0, fun t ht ↦ ht.1⟩
      set tStar : ℝ := sInf Bad
      have htStar_nn : 0 ≤ tStar := le_csInf hBad_ne fun t ht ↦ ht.1
      have htStar_cont : ContinuousWithinAt V₁ (Ici 0) tStar :=
        (hVderiv tStar htStar_nn).continuousWithinAt
      have hge1 : 1 ≤ V₁ tStar := by
        by_contra hlt1; push Not at hlt1
        obtain ⟨r, hr_pos, hr_lt⟩ := Metric.continuousWithinAt_iff.mp htStar_cont (1 - V₁ tStar)
          (sub_pos.mpr hlt1)
        obtain ⟨q, hq_bad, hq_dist⟩ :=
          Metric.mem_closure_iff.mp (csInf_mem_closure hBad_ne hBad_bdd) r hr_pos
        rw [dist_comm] at hq_dist
        have habs := hr_lt hq_bad.1 hq_dist; rw [Real.dist_eq] at habs
        linarith [hq_bad.2, (abs_lt.mp habs).2]
      have hle1 : V₁ tStar ≤ 1 := by
        rcases eq_or_lt_of_le htStar_nn with ht0 | ht_pos
        · rw [← ht0]; exact mem_ellipsoidSet_iff.mp hZ0
        · by_contra hgt1; push Not at hgt1
          have htStar_cat : ContinuousAt V₁ tStar :=
            (hVderiv tStar htStar_nn).continuousWithinAt.continuousAt (Ici_mem_nhds ht_pos)
          obtain ⟨r, hr_pos, hr_gt⟩ := Metric.continuousAt_iff.mp htStar_cat (V₁ tStar - 1)
            (sub_pos.mpr hgt1)
          let q : ℝ := max (tStar / 2) (tStar - r / 2)
          have hq_nn : 0 ≤ q := le_trans (by linarith) (le_max_left _ _)
          have hq_lt : q < tStar := max_lt (by linarith) (by linarith)
          have hq_dist : dist q tStar < r := by
            rw [Real.dist_eq, abs_sub_lt_iff]
            exact ⟨by linarith, by linarith [le_max_right (tStar / 2) (tStar - r / 2)]⟩
          have habs := hr_gt hq_dist; rw [Real.dist_eq] at habs
          linarith [csInf_le hBad_bdd ⟨hq_nn, by linarith [(abs_lt.mp habs).1]⟩]
      have hVeq1 : V₁ tStar = 1 := le_antisymm hle1 hge1
      have hd_neg : V₁' tStar < 0 := by
        have hd := hdiss tStar htStar_nn (hEllSub (mem_ellipsoidSet_iff.mpr hle1))
        rw [hVeq1] at hd; linarith [show 0 < 2 * δ + τ by positivity]
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hasDerivWithinAt_iff_tendsto_slope.mp (hVderiv tStar htStar_nn)).eventually
          (Iio_mem_nhds hd_neg))
      have hlb : ∀ q ∈ Bad, tStar + η ≤ q := by
        intro q hq_bad; by_contra hlt_eta; push Not at hlt_eta
        rcases lt_trichotomy q tStar with hqlt | rfl | hqgt
        · exact notMem_of_lt_csInf hqlt hBad_bdd hq_bad
        · linarith [hq_bad.2, hVeq1]
        · have hq_ball : q ∈ Metric.ball tStar η ∩ (Ici 0 \ {tStar}) :=
            ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqgt)]; linarith),
              ⟨hq_bad.1, ne_of_gt hqgt⟩⟩
          have hsl : slope V₁ tStar q < 0 := hη hq_ball
          rw [slope_def_field, hVeq1] at hsl
          have hmul := mul_lt_mul_of_pos_right hsl (sub_pos.mpr hqgt)
          rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hqgt).ne'] at hmul
          linarith [hq_bad.2, hmul]
      exact absurd (le_csInf hBad_ne hlb) (by linarith)
    have hmem_both : ∀ t ≥ 0, Z t ∈ ellipsoidSet P ∧ Z t ∈ symmetricPolytope S s := fun t ht ↦
      ⟨mem_ellipsoidSet_iff.mpr (hinv t ht), hEllSub (mem_ellipsoidSet_iff.mpr (hinv t ht))⟩
    have hVdecay : ∀ t ≥ 0, V₁ t ≤ Real.exp (-(2 * δ + τ) * t) * V₁ 0 := fun t ht ↦ by
      simpa only [neg_mul] using le_exp_neg_mul_of_hasDerivWithinAt_le
        (fun r hr ↦ ⟨hVderiv r hr, hdiss r hr (hmem_both r hr).2⟩) ht
    obtain ⟨CP, hCP_pos, hCP⟩ := exists_norm_sq_le_quadForm hP
    have hLipφ : LipschitzWith 1 ic.φ := hφ ▸ lipschitzWith_one_tanh
    obtain ⟨Ku, hKu⟩ := ic.exists_lipschitzWith_eval htri hLipφ
    have hV0_nn : 0 ≤ V₁ 0 := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (Z 0)
    let C0 : ℝ := Real.sqrt (CP * V₁ 0)
    let C : ℝ := max 1 (Ku : ℝ) * C0
    have hC_nn : 0 ≤ C := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.sqrt_nonneg _)
    have hZ_norm : ∀ t ≥ 0, ‖Z t‖ ≤ C0 * Real.exp (-δ * t) := fun t ht ↦ by
      have hexp_le : Real.exp (-(2 * δ + τ) * t) ≤ (Real.exp (-δ * t)) ^ 2 := by
        rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hsq : ‖Z t‖ ^ 2 ≤ (C0 * Real.exp (-δ * t)) ^ 2 :=
        (hCP (Z t)).trans ((mul_le_mul_of_nonneg_left (hVdecay t ht) hCP_pos.le).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le hV0_nn)
            hCP_pos.le).trans_eq
            (by dsimp only [C0]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hCP_pos.le hV0_nn)]; ring)))
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
    have hZu_bound : ∀ t ≥ 0,
        ‖Z t‖ ≤ C * Real.exp (-δ * t) ∧ ‖ic.eval htri (Z t)‖ ≤ C * Real.exp (-δ * t) := by
      intro t ht; have hZt := hZ_norm t ht
      have h1 : ‖Z t‖ ≤ C * Real.exp (-δ * t) := hZt.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left 1 (Ku : ℝ)) (Real.sqrt_nonneg _))
          (Real.exp_nonneg _))
      have hu_lip : ‖ic.eval htri (Z t)‖ ≤ (Ku : ℝ) * ‖Z t‖ := by
        simpa only [dist_zero_right, heq0] using hKu.dist_le_mul (Z t) 0
      have h2 : ‖ic.eval htri (Z t)‖ ≤ C * Real.exp (-δ * t) :=
        hu_lip.trans ((mul_le_mul_of_nonneg_left hZt Ku.coe_nonneg).trans (by
          dsimp only [C]; rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
            (Real.exp_nonneg _)))
      exact ⟨h1, h2⟩
    have htend : Filter.Tendsto Z Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_mul_exp_neg_atTop C hδ)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hZu_bound t ht).1
    exact ⟨hmem_both, hVdecay, htend, ⟨C, hC_nn, hZu_bound⟩⟩
  refine ⟨hEllSub, htraj, fun Z₀ hZ₀ ↦ ?_⟩
  rw [mem_roaSet_iff]
  have hsol := htraj (closedLoopSol A B ic htri Z₀) (by simpa only [closedLoopSol_zero] using hZ₀)
    (fun t _ ↦
      (hasDerivAt_closedLoopSol A B ic htri (hφ ▸ lipschitzWith_one_tanh) Z₀ t).hasDerivWithinAt)
  exact ⟨hEllSub hZ₀, hsol.2.2.1⟩

/-- Feedforward neural network specialization of `trunc_lyapunov_roa_certificate` for arbitrary
biases satisfying `nn.eval 0 = 0`. -/
theorem FeedforwardController.trunc_lyapunov_roa_certificate {n_z n₀ nᵤ ℓ : ℕ}
    (nn : FeedforwardController n₀ nᵤ ℓ) (hφ : nn.φ = Real.tanh)
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : nn.eval 0 = 0)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nn.totalNeurons → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hlmi1 : (-coreLyapunovMatrix A B P lam δ τ
      (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
        zMin zMax)).PosDef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef) :
    ellipsoidSet P ⊆ symmetricPolytope S s ∧
      ellipsoidSet P ⊆ roaSet A B nn.toIsolated nn.isStrictLowerTriangular_toIsolated S s := by
  have heq0' : nn.toIsolated.eval nn.isStrictLowerTriangular_toIsolated 0 = 0 := by
    rw [nn.toIsolated_eval_eq]; exact heq0
  have hcert := Papers.arxiv_2511_11997.trunc_lyapunov_roa_certificate A B nn.toIsolated
    nn.isStrictLowerTriangular_toIsolated (nn.toIsolated_φ.trans hφ) S hs zMin zMax hBox h0 heq0'
    hP hlam hδ hτ hlmi1 hlmi4
  exact ⟨hcert.1, hcert.2.2⟩

/-! ### 3. Infinite-Dimensional Reaction–Diffusion Modal Closed-Loop Stability -/

/-- Infinite-dimensional modal closed-loop ODE family
$\dot z_n(t) = (-\lambda_n + q_c) z_n(t) + \beta_n u_\phi(Z_{n_0}(t))$ for all $n \in \mathbb{N}$
and $t \ge 0$, where $Z_{n_0}(t) = (z_0(t), \dots, z_{n_0 - 1}(t))$. -/
def IsModalClosedLoopSol {nφ : ℕ} (n₀ : ℕ) (lamSys β : ℕ → ℝ) (qc : ℝ)
    (ic : IsolatedController n₀ 1 nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (z : ℕ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    let u := ic.eval htri (fun i : Fin n₀ ↦ z i.val t) 0
    ∀ n : ℕ, HasDerivWithinAt (z n) ((-lamSys n + qc) * z n t + β n * u) (Ici 0) t

theorem isModalClosedLoopSol_def {nφ : ℕ} (n₀ : ℕ) (lamSys β : ℕ → ℝ) (qc : ℝ)
    (ic : IsolatedController n₀ 1 nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (z : ℕ → ℝ → ℝ) :
    IsModalClosedLoopSol n₀ lamSys β qc ic htri z =
      ∀ t ≥ 0,
        let u := ic.eval htri (fun i : Fin n₀ ↦ z i.val t) 0
        ∀ n : ℕ, HasDerivWithinAt (z n) ((-lamSys n + qc) * z n t + β n * u) (Ici 0) t := by rfl

@[simp, grind =] theorem isModalClosedLoopSol_iff {nφ : ℕ} {n₀ : ℕ} {lamSys β : ℕ → ℝ} {qc : ℝ}
    {ic : IsolatedController n₀ 1 nφ} {htri : IsStrictLowerTriangular ic.Nvw} {z : ℕ → ℝ → ℝ} :
    IsModalClosedLoopSol n₀ lamSys β qc ic htri z ↔
      ∀ t ≥ 0,
        let u := ic.eval htri (fun i : Fin n₀ ↦ z i.val t) 0
        ∀ n : ℕ, HasDerivWithinAt (z n) ((-lamSys n + qc) * z n t + β n * u) (Ici 0) t := by rfl

/-- The first $n_0$ coordinates of any `IsModalClosedLoopSol` satisfy the truncated feedback ODE
on $[0, \infty)$. -/
theorem IsModalClosedLoopSol.hasDerivWithinAt_truncVec {nφ n₀ : ℕ} {lamSys β : ℕ → ℝ} {qc : ℝ}
    {ic : IsolatedController n₀ 1 nφ} {htri : IsStrictLowerTriangular ic.Nvw}
    {z : ℕ → ℝ → ℝ} (hz : IsModalClosedLoopSol n₀ lamSys β qc ic htri z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r (i : Fin n₀) ↦ z i.val r)
      (closedLoopField (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β) ic htri
        (fun i : Fin n₀ ↦ z i.val t)) (Ici 0) t := by
  have htrunc := hasDerivWithinAt_truncModalVec (n₀ := n₀) (lam := lamSys) (β := β) (qc := qc)
    (z := z) (u := fun r ↦ ic.eval htri (fun i : Fin n₀ ↦ z i.val r) 0) (s := Ici 0) (t := t)
    fun i ↦ hz t ht i.val
  have hu_eq : (fun _ : Fin 1 ↦ ic.eval htri (fun i : Fin n₀ ↦ z i.val t) 0) =
      ic.eval htri (fun i : Fin n₀ ↦ z i.val t) := funext fun j ↦ by fin_cases j; rfl
  rwa [hu_eq, ← closedLoopField_apply] at htrunc

/-- For $t > 0$, the first $n_0$ coordinates of any `IsModalClosedLoopSol` satisfy the two-sided
truncated feedback ODE. -/
theorem IsModalClosedLoopSol.hasDerivAt_truncVec {nφ n₀ : ℕ} {lamSys β : ℕ → ℝ} {qc : ℝ}
    {ic : IsolatedController n₀ 1 nφ} {htri : IsStrictLowerTriangular ic.Nvw}
    {z : ℕ → ℝ → ℝ} (hz : IsModalClosedLoopSol n₀ lamSys β qc ic htri z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r (i : Fin n₀) ↦ z i.val r)
      (closedLoopField (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β) ic htri
        (fun i : Fin n₀ ↦ z i.val t)) t :=
  (hz.hasDerivWithinAt_truncVec ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Global existence of a modal closed-loop solution $z : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$
from any initial modal sequence $z_0 : \mathbb{N} \to \mathbb{R}$ when $\varphi$ is Lipschitz. -/
theorem exists_isModalClosedLoopSol {nφ : ℕ} (n₀ : ℕ) (lamSys β : ℕ → ℝ) (qc : ℝ)
    (ic : IsolatedController n₀ 1 nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    {Kφ : NNReal} (hφ : LipschitzWith Kφ ic.φ) (z₀ : ℕ → ℝ) :
    ∃ z : ℕ → ℝ → ℝ, (∀ n : ℕ, z n 0 = z₀ n) ∧
      IsModalClosedLoopSol n₀ lamSys β qc ic htri z := by
  let A := truncStateMatrix n₀ lamSys qc; let B := truncInputMatrix n₀ β
  let Z₀ : Fin n₀ → ℝ := fun i ↦ z₀ i.val
  let Zsol : ℝ → Fin n₀ → ℝ := closedLoopSol A B ic htri Z₀
  let usol : ℝ → ℝ := fun r ↦ ic.eval htri (Zsol r) 0
  have hZ_cont : Continuous Zsol := continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_closedLoopSol A B ic htri hφ Z₀ r).continuousAt
  obtain ⟨Ku, hKu⟩ := ic.exists_lipschitzWith_eval htri hφ
  have hu_cont : Continuous usol :=
    (continuous_apply (0 : Fin 1)).comp (hKu.continuous.comp hZ_cont)
  let z : ℕ → ℝ → ℝ := fun n t ↦
    if hn : n < n₀ then Zsol t ⟨n, hn⟩
    else ODE.nonautFlowGlobal (fun r y ↦ (-lamSys n + qc) * y + β n * usol r) 0 (z₀ n) t
  have hz_head : ∀ t : ℝ, (fun i : Fin n₀ ↦ z i.val t) = Zsol t := fun t ↦
    funext fun i ↦ by simp [z, i.2]
  refine ⟨z, fun n ↦ ?_, fun t _ n ↦ ?_⟩
  · dsimp only [z]; split_ifs with hn
    · simp [Zsol, Z₀]
    · exact ODE.nonautFlowGlobal_init _ 0 (z₀ n)
  · rw [hz_head t]
    change HasDerivWithinAt (z n) ((-lamSys n + qc) * z n t + β n * usol t) (Ici 0) t
    by_cases hn : n < n₀
    · have hzn : z n = fun r ↦ Zsol r ⟨n, hn⟩ := funext fun r ↦ by simp [z, hn]
      rw [hzn]
      refine (((hasDerivAt_pi.mp (hasDerivAt_closedLoopSol A B ic htri hφ Z₀ t))
        ⟨n, hn⟩).congr_deriv ?_).hasDerivWithinAt
      rw [closedLoopField_apply, Pi.add_apply]
      have hA : (A *ᵥ Zsol t) ⟨n, hn⟩ = (-lamSys n + qc) * Zsol t ⟨n, hn⟩ := by
        rw [show A = truncStateMatrix n₀ lamSys qc from rfl, truncStateMatrix_def,
          Matrix.mulVec_diagonal]
      have hB : (B *ᵥ ic.eval htri (Zsol t)) ⟨n, hn⟩ = β n * usol t := by
        simp [B, Matrix.mulVec, dotProduct, usol]
      rw [hA, hB]
    · have hzn : z n =
          ODE.nonautFlowGlobal (fun r y ↦ (-lamSys n + qc) * y + β n * usol r) 0 (z₀ n) :=
        funext fun r ↦ by dsimp only [z]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hn
      rw [hzn]
      have hFn_cont : Continuous
          (Function.uncurry fun r (y : ℝ) ↦ (-lamSys n + qc) * y + β n * usol r) :=
        (continuous_const.mul continuous_snd).add
          (continuous_const.mul (hu_cont.comp continuous_fst))
      have hFn_lip : ∀ (r x y : ℝ),
          ‖((-lamSys n + qc) * x + β n * usol r) - ((-lamSys n + qc) * y + β n * usol r)‖ ≤
            |-lamSys n + qc| * ‖x - y‖ := fun r x y ↦ by
        have hsub : ((-lamSys n + qc) * x + β n * usol r) -
            ((-lamSys n + qc) * y + β n * usol r) = (-lamSys n + qc) * (x - y) := by ring
        rw [hsub, norm_mul, Real.norm_eq_abs]
      exact (ODE.hasDerivAt_nonautFlowGlobal
        (F := fun r y ↦ (-lamSys n + qc) * y + β n * usol r) hFn_cont hFn_lip 0 (z₀ n)
        t).hasDerivWithinAt

/-- **Bounded-spillover composite Lyapunov stability theorem**: for any `tanh` controller with
arbitrary biases satisfying `ic.eval htri 0 = 0` and `0 ∈ hypercubeSet zMin zMax`, when
`coreLyapunovMatrix` (with `shiftedTanhNormalizedBlock`) is negative definite,
$2(-\lambda_{k+n_0} + q_c + \delta) + 1/\alpha \le 0$ for all $k$, and $Q_3$ dominates
$\alpha\gamma (\sum \beta_{k+n_0}^2) \tilde{R}_u^T \tilde{R}_u$, both finite-cutoff and
infinite-mode composite Lyapunov functionals decay as $e^{-2\delta t}$, and
$\sum_{n=0}^\infty z_n(t)^2 \to 0$. -/
theorem theorem_lyapunov_stability_bounded_spillover {n_z n₀ nφ : ℕ}
    (lamSys β : ℕ → ℝ) (qc : ℝ)
    (ic : IsolatedController n₀ 1 nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hφ : ic.φ = Real.tanh)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : ic.eval htri 0 = 0)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nφ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ τ α γ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) (hγ : 0 < γ)
    (hβ_sum : Summable (fun k : ℕ ↦ (β (k + n₀)) ^ 2))
    (hlmi1 : (-coreLyapunovMatrix (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      P lam δ τ (ic.shiftedTanhNormalizedBlock htri zMin zMax)).PosDef)
    (hlmi2 : ∀ k : ℕ, 2 * (-lamSys (k + n₀) + qc + δ) + 1 / α ≤ 0)
    (hlmi3 : (lyapunovQ3 P lam τ -
      (α * γ * (∑' k : ℕ, (β (k + n₀)) ^ 2)) •
        ((tildeRu (ic.shiftedTanhNormalizedBlock htri zMin zMax))ᵀ *
         tildeRu (ic.shiftedTanhNormalizedBlock htri zMin zMax))).PosSemidef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef) :
    let A := truncStateMatrix n₀ lamSys qc; let B := truncInputMatrix n₀ β
    ellipsoidSet P ⊆ roaSet A B ic htri S s ∧
      ∀ z : ℕ → ℝ → ℝ, IsModalClosedLoopSol n₀ lamSys β qc ic htri z →
        (fun i : Fin n₀ ↦ z i.val 0) ∈ ellipsoidSet P →
        Summable (fun n : ℕ ↦ (z n 0) ^ 2) →
        let Z : ℝ → Fin n₀ → ℝ := fun t i ↦ z i.val t
        (∀ t ≥ 0, Z t ∈ ellipsoidSet P ∧ Z t ∈ symmetricPolytope S s) ∧
        (∀ (N : ℕ) (t : ℝ), 0 ≤ t →
          ∃ d : ℝ, HasDerivWithinAt (fun r ↦ dotProduct (Z r) (P *ᵥ Z r) +
              γ * ∑ k ∈ Finset.range N, (z (k + n₀) r) ^ 2) d (Ici 0) t ∧
            d + 2 * δ * (dotProduct (Z t) (P *ᵥ Z t) +
              γ * ∑ k ∈ Finset.range N, (z (k + n₀) t) ^ 2) ≤ 0) ∧
        (∀ (N : ℕ) (t : ℝ), 0 ≤ t →
          dotProduct (Z t) (P *ᵥ Z t) + γ * ∑ k ∈ Finset.range N, (z (k + n₀) t) ^ 2 ≤
            Real.exp (-2 * δ * t) *
              (dotProduct (Z 0) (P *ᵥ Z 0) + γ * ∑ k ∈ Finset.range N, (z (k + n₀) 0) ^ 2)) ∧
        (∀ t ≥ 0, Summable (fun k : ℕ ↦ (z (k + n₀) t) ^ 2) ∧
          Summable (fun n : ℕ ↦ (z n t) ^ 2)) ∧
        (∀ t ≥ 0, dotProduct (Z t) (P *ᵥ Z t) + γ * (∑' k : ℕ, (z (k + n₀) t) ^ 2) ≤
          Real.exp (-2 * δ * t) *
            (dotProduct (Z 0) (P *ᵥ Z 0) + γ * (∑' k : ℕ, (z (k + n₀) 0) ^ 2))) ∧
        Filter.Tendsto (fun t ↦ ∑' n : ℕ, (z n t) ^ 2) Filter.atTop (nhds 0) := by
  dsimp only
  set A := truncStateMatrix n₀ lamSys qc; set B := truncInputMatrix n₀ β
  set νStar := ic.preAct htri 0
  set mφ := shiftedTanhSectorLowerVec νStar (ic.preActLower zMin zMax) (ic.preActUpper zMin zMax)
  set rφ := tanhSectorUpperVec nφ
  set RβSq : ℝ := ∑' k : ℕ, (β (k + n₀)) ^ 2
  have htrunc := trunc_lyapunov_roa_certificate A B ic htri hφ S hs zMin zMax hBox h0 heq0
    hP hlam hδ hτ hlmi1 hlmi4
  refine ⟨htrunc.2.2, fun z hz_sol hz0_ell hz0_sum ↦ ?_⟩
  let Z : ℝ → Fin n₀ → ℝ := fun t i ↦ z i.val t
  obtain ⟨hZ_mem, hV1_decay, -, -⟩ :=
    htrunc.2.1 Z hz0_ell fun t ht ↦ hz_sol.hasDerivWithinAt_truncVec ht
  have hVN_deriv : ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      let u0 := ic.eval htri (Z t) 0
      let d := (dotProduct (closedLoopField A B ic htri (Z t)) (P *ᵥ Z t) +
        dotProduct (Z t) (P *ᵥ closedLoopField A B ic htri (Z t))) +
        γ * ∑ k ∈ Finset.range N,
          2 * z (k + n₀) t * ((-lamSys (k + n₀) + qc) * z (k + n₀) t + β (k + n₀) * u0)
      HasDerivWithinAt (fun r ↦ dotProduct (Z r) (P *ᵥ Z r) +
        γ * ∑ k ∈ Finset.range N, (z (k + n₀) r) ^ 2) d (Ici 0) t ∧
      d + 2 * δ * (dotProduct (Z t) (P *ᵥ Z t) +
        γ * ∑ k ∈ Finset.range N, (z (k + n₀) t) ^ 2) ≤ 0 := by
    intro N t ht; dsimp only
    let u0 := ic.eval htri (Z t) 0
    have hd1 := hasDerivWithinAt_quadForm P (hz_sol.hasDerivWithinAt_truncVec ht)
    have hd_tail : HasDerivWithinAt (fun r ↦ ∑ k ∈ Finset.range N, (z (k + n₀) r) ^ 2)
        (∑ k ∈ Finset.range N,
          2 * z (k + n₀) t * ((-lamSys (k + n₀) + qc) * z (k + n₀) t + β (k + n₀) * u0))
        (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun k _ ↦
        ((hz_sol t ht (k + n₀)).pow 2).congr_deriv (by dsimp only [u0, Z]; ring)
    refine ⟨hd1.add (hd_tail.const_mul γ), ?_⟩
    obtain ⟨hu, hdiss1⟩ := pointwise_lyapunov_dissipation A B ic htri hφ S s zMin zMax
      hBox h0 heq0 P hlam δ τ hlmi1 (hZ_mem t ht).2
    let x := shiftedNormalizedVecAct ic.φ νStar mφ rφ (ic.preAct htri (Z t))
    have hq3_spill : α * γ * RβSq * u0 ^ 2 ≤
        dotProduct (Sum.elim (Z t) x) (lyapunovQ3 P lam τ *ᵥ Sum.elim (Z t) x) := by
      have hpsd := hlmi3.dotProduct_mulVec_nonneg (Sum.elim (Z t) x)
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, tildeRu_gram_quadForm_eq, ← hu] at hpsd
      have hu_sq : dotProduct (ic.eval htri (Z t)) (ic.eval htri (Z t)) = u0 ^ 2 := by
        rw [dotProduct, Fin.sum_univ_one, sq]
      rw [hu_sq] at hpsd; linarith
    have hyoung : ∀ k : ℕ,
        2 * z (k + n₀) t * ((-lamSys (k + n₀) + qc) * z (k + n₀) t + β (k + n₀) * u0) +
          2 * δ * (z (k + n₀) t) ^ 2 ≤ α * (β (k + n₀)) ^ 2 * u0 ^ 2 := fun k ↦ by
      have hdiv : 0 ≤ (z (k + n₀) t - α * β (k + n₀) * u0) ^ 2 / α :=
        div_nonneg (sq_nonneg _) hα.le
      have hid : (z (k + n₀) t - α * β (k + n₀) * u0) ^ 2 / α =
          (1 / α) * (z (k + n₀) t) ^ 2 + α * (β (k + n₀)) ^ 2 * u0 ^ 2 -
            2 * z (k + n₀) t * (β (k + n₀) * u0) := by field_simp [hα.ne']; ring
      have hk_neg := mul_nonpos_of_nonpos_of_nonneg (hlmi2 k) (sq_nonneg (z (k + n₀) t))
      linarith
    have hsum_le : (∑ k ∈ Finset.range N,
          (2 * z (k + n₀) t * ((-lamSys (k + n₀) + qc) * z (k + n₀) t + β (k + n₀) * u0) +
            2 * δ * (z (k + n₀) t) ^ 2)) ≤ α * RβSq * u0 ^ 2 := by
      calc
        _ ≤ ∑ k ∈ Finset.range N, α * (β (k + n₀)) ^ 2 * u0 ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hyoung k
        _ = α * (∑ k ∈ Finset.range N, (β (k + n₀)) ^ 2) * u0 ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ α * RβSq * u0 ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hβ_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _) hα.le) (sq_nonneg u0)
    have hγ_sum := mul_le_mul_of_nonneg_left hsum_le hγ.le
    have hsplit : γ * ∑ k ∈ Finset.range N,
          (2 * z (k + n₀) t * ((-lamSys (k + n₀) + qc) * z (k + n₀) t + β (k + n₀) * u0) +
            2 * δ * (z (k + n₀) t) ^ 2) =
        γ * (∑ k ∈ Finset.range N,
          2 * z (k + n₀) t * ((-lamSys (k + n₀) + qc) * z (k + n₀) t + β (k + n₀) * u0)) +
          2 * δ * (γ * ∑ k ∈ Finset.range N, (z (k + n₀) t) ^ 2) := by
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]; ring
    linarith [hdiss1, hq3_spill, hγ_sum, hsplit]
  have hVN_decay : ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      dotProduct (Z t) (P *ᵥ Z t) + γ * ∑ k ∈ Finset.range N, (z (k + n₀) t) ^ 2 ≤
        Real.exp (-2 * δ * t) *
          (dotProduct (Z 0) (P *ᵥ Z 0) + γ * ∑ k ∈ Finset.range N, (z (k + n₀) 0) ^ 2) :=
    fun N t ht ↦ by
      have h := le_exp_neg_mul_of_hasDerivWithinAt_le
        (c := 2 * δ) (fun r hr ↦ hVN_deriv N r hr) ht
      simpa only [show -(2 * δ * t) = -2 * δ * t by ring] using h
  have hz0_tail : Summable (fun k : ℕ ↦ (z (k + n₀) 0) ^ 2) :=
    (summable_nat_add_iff n₀).mpr hz0_sum
  let V0 : ℝ := dotProduct (Z 0) (P *ᵥ Z 0) + γ * ∑' k : ℕ, (z (k + n₀) 0) ^ 2
  have hVN_bound : ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      dotProduct (Z t) (P *ᵥ Z t) + γ * ∑ k ∈ Finset.range N, (z (k + n₀) t) ^ 2 ≤
        Real.exp (-2 * δ * t) * V0 := fun N t ht ↦ by
    have hsub :
        dotProduct (Z 0) (P *ᵥ Z 0) + γ * ∑ k ∈ Finset.range N, (z (k + n₀) 0) ^ 2 ≤ V0 := by
      dsimp only [V0]
      linarith [mul_le_mul_of_nonneg_left
        (hz0_tail.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _) hγ.le]
    exact (hVN_decay N t ht).trans (mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _))
  have hsum_and_V : ∀ t ≥ 0,
      (Summable (fun k : ℕ ↦ (z (k + n₀) t) ^ 2) ∧ Summable (fun n : ℕ ↦ (z n t) ^ 2)) ∧
      dotProduct (Z t) (P *ᵥ Z t) + γ * (∑' k : ℕ, (z (k + n₀) t) ^ 2) ≤
        Real.exp (-2 * δ * t) * V0 := by
    intro t ht
    have hpart_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (z (k + n₀) t) ^ 2 ≤
        (Real.exp (-2 * δ * t) * V0 - dotProduct (Z t) (P *ᵥ Z t)) / γ := fun N ↦ by
      rw [le_div_iff₀ hγ]; linarith [hVN_bound N t ht]
    have htail : Summable (fun k : ℕ ↦ (z (k + n₀) t) ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart_le
    have htsum_le := Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart_le
    rw [le_div_iff₀ hγ] at htsum_le
    exact ⟨⟨htail, (summable_nat_add_iff n₀).mp htail⟩, by linarith⟩
  obtain ⟨CP, hCP_pos, hCP⟩ := exists_norm_sq_le_quadForm hP
  have htend_l2 : Filter.Tendsto (fun t ↦ ∑' n : ℕ, (z n t) ^ 2) Filter.atTop (nhds 0) := by
    let Ctot : ℝ := ((n₀ : ℝ) * CP * dotProduct (Z 0) (P *ᵥ Z 0)) + V0 / γ
    have hexp_tend : Filter.Tendsto (fun t : ℝ ↦ Ctot * Real.exp (-2 * δ * t))
        Filter.atTop (nhds 0) := by
      simpa only [neg_mul] using tendsto_const_mul_exp_neg_atTop Ctot (by positivity : 0 < 2 * δ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) ?_ hexp_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨⟨_, hall⟩, hVt⟩ := hsum_and_V t ht
    have hhead : ∑ i ∈ Finset.range n₀, (z i t) ^ 2 ≤
        ((n₀ : ℝ) * CP * dotProduct (Z 0) (P *ᵥ Z 0)) * Real.exp (-2 * δ * t) := by
      have hi_le : ∀ i ∈ Finset.range n₀, (z i t) ^ 2 ≤ ‖Z t‖ ^ 2 := fun i hi ↦ by
        let idx : Fin n₀ := ⟨i, Finset.mem_range.mp hi⟩
        have h1 : |Z t idx| ≤ ‖Z t‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Z t) idx
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hV0_nn : 0 ≤ dotProduct (Z 0) (P *ᵥ Z 0) := by
        simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (Z 0)
      have hV1_le : dotProduct (Z t) (P *ᵥ Z t) ≤
          Real.exp (-2 * δ * t) * dotProduct (Z 0) (P *ᵥ Z 0) :=
        (hV1_decay t ht).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hV0_nn)
      calc
        ∑ i ∈ Finset.range n₀, (z i t) ^ 2 ≤ ∑ _ ∈ Finset.range n₀, ‖Z t‖ ^ 2 :=
            Finset.sum_le_sum hi_le
        _ = (n₀ : ℝ) * ‖Z t‖ ^ 2 := by simp
        _ ≤ (n₀ : ℝ) * (CP * dotProduct (Z t) (P *ᵥ Z t)) :=
            mul_le_mul_of_nonneg_left (hCP (Z t)) (Nat.cast_nonneg n₀)
        _ ≤ (n₀ : ℝ) * (CP * (Real.exp (-2 * δ * t) * dotProduct (Z 0) (P *ᵥ Z 0))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hV1_le hCP_pos.le) (Nat.cast_nonneg n₀)
        _ = ((n₀ : ℝ) * CP * dotProduct (Z 0) (P *ᵥ Z 0)) * Real.exp (-2 * δ * t) := by ring
    have hV1_nn : 0 ≤ dotProduct (Z t) (P *ᵥ Z t) := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (Z t)
    have htail_le : (∑' k : ℕ, (z (k + n₀) t) ^ 2) ≤ (V0 / γ) * Real.exp (-2 * δ * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith [hVt, hV1_nn]
    rw [(hall.sum_add_tsum_nat_add n₀).symm]; dsimp only [Ctot]; linarith [hhead, htail_le]
  exact ⟨hZ_mem, fun N t ht ↦ ⟨_, hVN_deriv N t ht⟩, hVN_decay,
    fun t ht ↦ (hsum_and_V t ht).1, fun t ht ↦ (hsum_and_V t ht).2, htend_l2⟩

private lemma abs_modal_tail_le_of_hasDerivWithinAt {zn u : ℝ → ℝ} {μ δ βn M : ℝ}
    (hμδ : 0 < μ - δ) (hM : 0 ≤ M)
    (hzn : ∀ r ≥ 0, HasDerivWithinAt zn (-μ * zn r + βn * u r) (Ici 0) r)
    (hu : ∀ r ≥ 0, |u r| ≤ M * Real.exp (-δ * r)) {t : ℝ} (ht : 0 ≤ t) :
    |zn t| ≤ (|zn 0| + |βn| * M / (μ - δ)) * Real.exp (-δ * t) := by
  let w : ℝ → ℝ := fun r ↦ Real.exp (μ * r) * zn r
  let H : ℝ → ℝ := fun r ↦ (|βn| * M / (μ - δ)) * (Real.exp ((μ - δ) * r) - 1)
  have hw_deriv : ∀ r ≥ 0, HasDerivWithinAt w (Real.exp (μ * r) * (βn * u r)) (Ici 0) r :=
    fun r hr ↦ by
    have hexp : HasDerivWithinAt (fun q ↦ Real.exp (μ * q)) (Real.exp (μ * r) * μ) (Ici 0) r := by
      simpa only [mul_one] using (((hasDerivAt_id' r).const_mul μ).exp).hasDerivWithinAt
    exact (hexp.mul (hzn r hr)).congr_deriv (by ring)
  have hH_deriv : ∀ r : ℝ, HasDerivAt H ((|βn| * M) * Real.exp ((μ - δ) * r)) r := fun r ↦ by
    have hexp : HasDerivAt (fun q ↦ Real.exp ((μ - δ) * q) - 1)
        (Real.exp ((μ - δ) * r) * (μ - δ)) r := by
      simpa only [mul_one] using (((hasDerivAt_id' r).const_mul (μ - δ)).exp).sub_const 1
    exact (hexp.const_mul (|βn| * M / (μ - δ))).congr_deriv (by field_simp [hμδ.ne'])
  have hdom : ∀ r ≥ 0, |Real.exp (μ * r) * (βn * u r)| ≤
      (|βn| * M) * Real.exp ((μ - δ) * r) := fun r hr ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (μ * r) * (|βn| * |u r|) ≤ Real.exp (μ * r) * (|βn| * (M * Real.exp (-δ * r))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu r hr) (abs_nonneg βn)) (Real.exp_nonneg _)
      _ = (|βn| * M) * (Real.exp (μ * r) * Real.exp (-δ * r)) := by ring
      _ = (|βn| * M) * Real.exp ((μ - δ) * r) := by rw [← Real.exp_add]; congr 2; ring
  have hupper : w t - H t ≤ w 0 - H 0 := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun r hr ↦ ((hw_deriv r hr).sub (hH_deriv r).hasDerivWithinAt).continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (((hw_deriv r hr.le).hasDerivAt (Ici_mem_nhds hr)).sub
          (hH_deriv r)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ?_) (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    rw [interior_Ici] at hr
    rw [(((hw_deriv r hr.le).hasDerivAt (Ici_mem_nhds hr)).sub (hH_deriv r)).deriv]
    linarith [le_abs_self (Real.exp (μ * r) * (βn * u r)), hdom r hr.le]
  have hlower : -w t - H t ≤ -w 0 - H 0 := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun r hr ↦ (((hw_deriv r hr).neg).sub (hH_deriv r).hasDerivWithinAt).continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact ((((hw_deriv r hr.le).hasDerivAt (Ici_mem_nhds hr)).neg).sub
          (hH_deriv r)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ?_) (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    rw [interior_Ici] at hr
    rw [((((hw_deriv r hr.le).hasDerivAt (Ici_mem_nhds hr)).neg).sub (hH_deriv r)).deriv]
    linarith [neg_le_abs (Real.exp (μ * r) * (βn * u r)), hdom r hr.le]
  have hH0 : H 0 = 0 := by simp [H]
  have hw0 : w 0 = zn 0 := by simp [w]
  rw [hH0, hw0, sub_zero] at hupper hlower
  have habs_wt : |w t| ≤ |zn 0| + H t := abs_le.mpr
    ⟨by linarith [neg_le_abs (zn 0), hlower], by linarith [le_abs_self (zn 0), hupper]⟩
  have hwt_le : Real.exp (μ * t) * |zn t| ≤
      (|zn 0| + |βn| * M / (μ - δ)) * Real.exp ((μ - δ) * t) := by
    have h1 : |w t| = Real.exp (μ * t) * |zn t| := by
      simp [w, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_ge1 : 1 ≤ Real.exp ((μ - δ) * t) := Real.one_le_exp (mul_nonneg hμδ.le ht)
    have hcoef_nn : 0 ≤ |βn| * M / (μ - δ) := div_nonneg (mul_nonneg (abs_nonneg βn) hM) hμδ.le
    dsimp only [H] at habs_wt
    nlinarith [abs_nonneg (zn 0), hexp_ge1, hcoef_nn, habs_wt, h1]
  have hmul := mul_le_mul_of_nonneg_left hwt_le (Real.exp_nonneg (-μ * t))
  have hlhs : Real.exp (-μ * t) * (Real.exp (μ * t) * |zn t|) = |zn t| := by
    rw [← mul_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-μ * t) * ((|zn 0| + |βn| * M / (μ - δ)) * Real.exp ((μ - δ) * t)) =
      (|zn 0| + |βn| * M / (μ - δ)) * Real.exp (-δ * t) := by
    calc
      _ = (|zn 0| + |βn| * M / (μ - δ)) * (Real.exp (-μ * t) * Real.exp ((μ - δ) * t)) := by ring
      _ = (|zn 0| + |βn| * M / (μ - δ)) * Real.exp (-δ * t) := by
          rw [← Real.exp_add]; congr 2; ring
  rwa [hlhs, hrhs] at hmul

/-- **Dirichlet resolvent-weighted modal stability theorem**: for any `tanh` controller with
arbitrary biases satisfying `ic.eval htri 0 = 0` and `0 ∈ hypercubeSet zMin zMax`, when
`coreLyapunovMatrix` (with `shiftedTanhNormalizedBlock`) is negative definite, `stateConstraintLMI`
is positive semidefinite, $-\lambda_k + q_c < -\delta$ for $k \ge n_0$, and
$\sum_{k=0}^\infty (\beta_{k+n_0} / (\lambda_{k+n_0} - q_c - \delta))^2 < \infty$,
$\mathcal{E}(P) \subseteq \mathcal{R}$ and every modal closed-loop solution starting in
$\mathcal{E}(P) \cap \ell^2$ satisfies $\sum_{n=0}^\infty z_n(t)^2 \le C e^{-2\delta t}$. -/
theorem theorem_lyapunov_stability_dirichlet_resolvent {n_z n₀ nφ : ℕ}
    (lamSys β : ℕ → ℝ) (qc : ℝ)
    (ic : IsolatedController n₀ 1 nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (hφ : ic.φ = Real.tanh)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : ic.eval htri 0 = 0)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nφ → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hlmi1 : (-coreLyapunovMatrix (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      P lam δ τ (ic.shiftedTanhNormalizedBlock htri zMin zMax)).PosDef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef)
    (hstab : ∀ k ≥ n₀, -lamSys k + qc < -δ)
    (hres_sum : Summable (fun k : ℕ ↦ (β (k + n₀) / (lamSys (k + n₀) - qc - δ)) ^ 2)) :
    let A := truncStateMatrix n₀ lamSys qc; let B := truncInputMatrix n₀ β
    ellipsoidSet P ⊆ roaSet A B ic htri S s ∧
      ∀ z : ℕ → ℝ → ℝ, IsModalClosedLoopSol n₀ lamSys β qc ic htri z →
        (fun i : Fin n₀ ↦ z i.val 0) ∈ ellipsoidSet P →
        Summable (fun n : ℕ ↦ (z n 0) ^ 2) →
        (∀ t ≥ 0, (fun i : Fin n₀ ↦ z i.val t) ∈ ellipsoidSet P ∧
          (fun i : Fin n₀ ↦ z i.val t) ∈ symmetricPolytope S s) ∧
        (∀ t ≥ 0, Summable (fun n : ℕ ↦ (z n t) ^ 2)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, (∑' n : ℕ, (z n t) ^ 2) ≤ C * Real.exp (-2 * δ * t)) ∧
        Filter.Tendsto (fun t ↦ ∑' n : ℕ, (z n t) ^ 2) Filter.atTop (nhds 0) := by
  dsimp only
  set A := truncStateMatrix n₀ lamSys qc; set B := truncInputMatrix n₀ β
  have htrunc := trunc_lyapunov_roa_certificate A B ic htri hφ S hs zMin zMax hBox h0 heq0
    hP hlam hδ hτ hlmi1 hlmi4
  refine ⟨htrunc.2.2, fun z hz_sol hz0_ell hz0_sum ↦ ?_⟩
  let Z : ℝ → Fin n₀ → ℝ := fun t i ↦ z i.val t
  obtain ⟨hZ_mem, -, -, ⟨M, hM_nn, hM_bound⟩⟩ :=
    htrunc.2.1 Z hz0_ell fun t ht ↦ hz_sol.hasDerivWithinAt_truncVec ht
  have hu_bound : ∀ r ≥ 0, |ic.eval htri (Z r) 0| ≤ M * Real.exp (-δ * r) := fun r hr ↦ by
    have h0' : |ic.eval htri (Z r) 0| ≤ ‖ic.eval htri (Z r)‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (ic.eval htri (Z r)) 0
    exact h0'.trans (hM_bound r hr).2
  have hz0_tail : Summable (fun k : ℕ ↦ (z (k + n₀) 0) ^ 2) :=
    (summable_nat_add_iff n₀).mpr hz0_sum
  have htail_sq : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → (z (k + n₀) t) ^ 2 ≤
      (2 * (z (k + n₀) 0) ^ 2 + 2 * M ^ 2 * (β (k + n₀) / (lamSys (k + n₀) - qc - δ)) ^ 2) *
        Real.exp (-2 * δ * t) := by
    intro k t ht; set n := k + n₀
    have hμδ : 0 < (lamSys n - qc) - δ := by linarith [hstab n (Nat.le_add_left n₀ k)]
    have habs := abs_modal_tail_le_of_hasDerivWithinAt (μ := lamSys n - qc) (βn := β n)
      hμδ hM_nn (fun r hr ↦ (hz_sol r hr n).congr_deriv (by dsimp only [Z]; ring)) hu_bound ht
    have hsq_both : |z n t| ^ 2 ≤
        ((|z n 0| + |β n| * M / ((lamSys n - qc) - δ)) * Real.exp (-δ * t)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow, sq (Real.exp (-δ * t)), ← Real.exp_add,
      show -δ * t + -δ * t = -2 * δ * t by ring] at hsq_both
    let a := |z n 0|; let b := |β n| * M / ((lamSys n - qc) - δ)
    have hab2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hb2 : b ^ 2 = M ^ 2 * (β n / (lamSys n - qc - δ)) ^ 2 := by
      dsimp only [b]; rw [show (lamSys n - qc) - δ = lamSys n - qc - δ by ring]
      rw [div_pow, div_pow, mul_pow, sq_abs]; ring
    exact hsq_both.trans (mul_le_mul_of_nonneg_right
      (by linarith [hab2, sq_abs (z n 0), hb2]) (Real.exp_nonneg _))
  let domSeq : ℕ → ℝ := fun k ↦
    2 * (z (k + n₀) 0) ^ 2 + 2 * M ^ 2 * (β (k + n₀) / (lamSys (k + n₀) - qc - δ)) ^ 2
  have hdom_sum : Summable domSeq := (hz0_tail.mul_left 2).add (hres_sum.mul_left (2 * M ^ 2))
  have hsum_all : ∀ t ≥ 0, Summable (fun n : ℕ ↦ (z n t) ^ 2) := fun t ht ↦
    (summable_nat_add_iff n₀).mp (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ htail_sq k t ht) (hdom_sum.mul_right (Real.exp (-2 * δ * t))))
  let C : ℝ := (n₀ : ℝ) * M ^ 2 + ∑' k : ℕ, domSeq k
  have hC_nn : 0 ≤ C := add_nonneg (by positivity)
    (tsum_nonneg fun k ↦ by dsimp only [domSeq]; positivity)
  have hl2_decay : ∀ t ≥ 0, (∑' n : ℕ, (z n t) ^ 2) ≤ C * Real.exp (-2 * δ * t) := fun t ht ↦ by
    have hall := hsum_all t ht
    have htail : Summable (fun k : ℕ ↦ (z (k + n₀) t) ^ 2) := (summable_nat_add_iff n₀).mpr hall
    rw [(hall.sum_add_tsum_nat_add n₀).symm]
    have hhead :
        ∑ i ∈ Finset.range n₀, (z i t) ^ 2 ≤ ((n₀ : ℝ) * M ^ 2) * Real.exp (-2 * δ * t) := by
      have hi_le : ∀ i ∈ Finset.range n₀, (z i t) ^ 2 ≤ M ^ 2 * Real.exp (-2 * δ * t) := by
        intro i hi; let idx : Fin n₀ := ⟨i, Finset.mem_range.mp hi⟩
        have hpi : |Z t idx| ≤ ‖Z t‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Z t) idx
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpi.trans (hM_bound t ht).1) 2
        rw [sq_abs, mul_pow, sq (Real.exp (-δ * t)), ← Real.exp_add] at hsq
        simpa only [show -δ * t + -δ * t = -2 * δ * t by ring] using hsq
      exact (Finset.sum_le_sum hi_le).trans_eq (by simp [mul_assoc])
    have htail_tsum : (∑' k : ℕ, (z (k + n₀) t) ^ 2) ≤
        (∑' k : ℕ, domSeq k) * Real.exp (-2 * δ * t) :=
      (htail.tsum_le_tsum (fun k ↦ htail_sq k t ht)
        (hdom_sum.mul_right (Real.exp (-2 * δ * t)))).trans_eq tsum_mul_right
    dsimp only [C]; linarith [hhead, htail_tsum]
  have hexp_tend : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * δ * t))
      Filter.atTop (nhds 0) := by
    simpa only [neg_mul] using tendsto_const_mul_exp_neg_atTop C (by positivity : 0 < 2 * δ)
  have htend : Filter.Tendsto (fun t ↦ ∑' n : ℕ, (z n t) ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) ?_ hexp_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hl2_decay t ht
  exact ⟨hZ_mem, hsum_all, ⟨C, hC_nn, hl2_decay⟩, htend⟩

/-- Feedforward neural network specialization of `theorem_lyapunov_stability_bounded_spillover`
for arbitrary biases satisfying `nn.eval 0 = 0`. -/
theorem FeedforwardController.theorem_lyapunov_stability_bounded_spillover {n_z n₀ ℓ : ℕ}
    (nn : FeedforwardController n₀ 1 ℓ) (hφ : nn.φ = Real.tanh)
    (lamSys β : ℕ → ℝ) (qc : ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : nn.eval 0 = 0)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nn.totalNeurons → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ τ α γ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) (hγ : 0 < γ)
    (hβ_sum : Summable (fun k : ℕ ↦ (β (k + n₀)) ^ 2))
    (hlmi1 : (-coreLyapunovMatrix (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      P lam δ τ (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
        zMin zMax)).PosDef)
    (hlmi2 : ∀ k : ℕ, 2 * (-lamSys (k + n₀) + qc + δ) + 1 / α ≤ 0)
    (hlmi3 : (lyapunovQ3 P lam τ - (α * γ * (∑' k : ℕ, (β (k + n₀)) ^ 2)) •
      ((tildeRu (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
        zMin zMax))ᵀ *
        tildeRu (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
          zMin zMax))).PosSemidef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef) :
    ellipsoidSet P ⊆ roaSet (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      nn.toIsolated nn.isStrictLowerTriangular_toIsolated S s ∧
      ∀ z : ℕ → ℝ → ℝ,
        IsModalClosedLoopSol n₀ lamSys β qc nn.toIsolated nn.isStrictLowerTriangular_toIsolated z →
        (fun i : Fin n₀ ↦ z i.val 0) ∈ ellipsoidSet P → Summable (fun n : ℕ ↦ (z n 0) ^ 2) →
        (∀ t ≥ 0, dotProduct (fun i : Fin n₀ ↦ z i.val t) (P *ᵥ fun i : Fin n₀ ↦ z i.val t) +
            γ * (∑' k : ℕ, (z (k + n₀) t) ^ 2) ≤
          Real.exp (-2 * δ * t) *
            (dotProduct (fun i : Fin n₀ ↦ z i.val 0) (P *ᵥ fun i : Fin n₀ ↦ z i.val 0) +
              γ * (∑' k : ℕ, (z (k + n₀) 0) ^ 2))) ∧
        Filter.Tendsto (fun t ↦ ∑' n : ℕ, (z n t) ^ 2) Filter.atTop (nhds 0) := by
  have heq0' : nn.toIsolated.eval nn.isStrictLowerTriangular_toIsolated 0 = 0 := by
    rw [nn.toIsolated_eval_eq]; exact heq0
  have hmain := Papers.arxiv_2511_11997.theorem_lyapunov_stability_bounded_spillover
    lamSys β qc nn.toIsolated nn.isStrictLowerTriangular_toIsolated (nn.toIsolated_φ.trans hφ)
    S hs zMin zMax hBox h0 heq0' hP hlam hδ hτ hα hγ hβ_sum hlmi1 hlmi2 hlmi3 hlmi4
  exact ⟨hmain.1, fun z hz hz0 hsum ↦
    ⟨(hmain.2 z hz hz0 hsum).2.2.2.2.1, (hmain.2 z hz hz0 hsum).2.2.2.2.2⟩⟩

/-- Feedforward neural network specialization of `theorem_lyapunov_stability_dirichlet_resolvent`
for arbitrary biases satisfying `nn.eval 0 = 0`. -/
theorem FeedforwardController.theorem_lyapunov_stability_dirichlet_resolvent {n_z n₀ ℓ : ℕ}
    (nn : FeedforwardController n₀ 1 ℓ) (hφ : nn.φ = Real.tanh)
    (lamSys β : ℕ → ℝ) (qc : ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : nn.eval 0 = 0)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nn.totalNeurons → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hlmi1 : (-coreLyapunovMatrix (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      P lam δ τ (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
        zMin zMax)).PosDef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef)
    (hstab : ∀ k ≥ n₀, -lamSys k + qc < -δ)
    (hres_sum : Summable (fun k : ℕ ↦ (β (k + n₀) / (lamSys (k + n₀) - qc - δ)) ^ 2)) :
    ellipsoidSet P ⊆ roaSet (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      nn.toIsolated nn.isStrictLowerTriangular_toIsolated S s ∧
      ∀ z : ℕ → ℝ → ℝ,
        IsModalClosedLoopSol n₀ lamSys β qc nn.toIsolated nn.isStrictLowerTriangular_toIsolated z →
        (fun i : Fin n₀ ↦ z i.val 0) ∈ ellipsoidSet P → Summable (fun n : ℕ ↦ (z n 0) ^ 2) →
        (∀ t ≥ 0, (fun i : Fin n₀ ↦ z i.val t) ∈ ellipsoidSet P ∧
          (fun i : Fin n₀ ↦ z i.val t) ∈ symmetricPolytope S s) ∧
        (∀ t ≥ 0, Summable (fun n : ℕ ↦ (z n t) ^ 2)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, (∑' n : ℕ, (z n t) ^ 2) ≤ C * Real.exp (-2 * δ * t)) ∧
        Filter.Tendsto (fun t ↦ ∑' n : ℕ, (z n t) ^ 2) Filter.atTop (nhds 0) := by
  have heq0' : nn.toIsolated.eval nn.isStrictLowerTriangular_toIsolated 0 = 0 := by
    rw [nn.toIsolated_eval_eq]; exact heq0
  exact Papers.arxiv_2511_11997.theorem_lyapunov_stability_dirichlet_resolvent
    lamSys β qc nn.toIsolated nn.isStrictLowerTriangular_toIsolated (nn.toIsolated_φ.trans hφ)
    S hs zMin zMax hBox h0 heq0' hP hlam hδ hτ hlmi1 hlmi4 hstab hres_sum

end Papers.arxiv_2511_11997
