module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.LyapunovDescent

/-!
# Repaired One-Step Lyapunov Descent

One-step primal-dual Lyapunov descent inequality along both the reduced trajectory
`dpp2ReducedState` and the full two-tier trajectory `dpp2GenState` with decoupled dual stepsize
$\tau > 0$ and penalty $\rho > 0$, together with noiseless descent and positivity of the
stationarity-rate coefficient $\zeta_5$, from Zichong Ou, Dandan Wang, Zixuan Liu, and Jie Lu,
*Distributed Nonconvex Optimization with Double Privacy Protection and Exact Convergence*
(`arXiv:2511.02283v1`), proved under standard Lean axioms.

## Main declarations

- **Damping-coefficient positivity**: `lyapZeta5_pos`.
- **One-step Lyapunov descent**: `lyapunovV_dpp2ReducedState_succ_sub_le`,
  `lyapunovV_dpp2GenState_succ_sub_le`, `lyapunovV_dpp2GenState_noiseless_succ_le`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section IV-A, Lemma 1, Eq. (29) (`single-column_SupplementaryMaterial.tex:442-454`), and
  Appendix A, Eqs. (46)–(52) (`single-column_SupplementaryMaterial.tex:708-790`):
  `lyapunovV_dpp2ReducedState_succ_sub_le`, `lyapunovV_dpp2GenState_succ_sub_le`,
  `lyapunovV_dpp2GenState_noiseless_succ_le`.
- Section IV-A, Theorem 1 and Eqs. (23)–(27)
  (`single-column_SupplementaryMaterial.tex:420-436, 480-498`): `lyapZeta5_pos`.

## Formalization Notes

- As established by `lemma1_unamended_counterexample` and
  `dpp2State_tau_eq_rho_divergence_counterexample` in `LyapunovDescent.lean`, the unamended
  $\tau = \rho$ parameter regime (Eqs. (24)–(27),
  `single-column_SupplementaryMaterial.tex:431-436`) omits
  $\frac{1}{2}\|\mathbf{s}^k\|_{\mathbf{G}^2\mathbf{K}}^2$ in Eq. (46)
  (`single-column_SupplementaryMaterial.tex:708-722`), replaces
  $\underline{\lambda}_{\mathbf{G}} = \bar{\lambda}_{\mathbf{G}} / \kappa_{\mathbf{G}}$ by
  $\bar{\lambda}_{\mathbf{G}}$ in $\xi_3$, and writes $-\mathbf{J}\mathbf{w}^k$ for
  $+\mathbf{J}\mathbf{w}^k$ in Eq. (42) (`single-column_SupplementaryMaterial.tex:686-689`).
  Decoupling the dual stepsize $\tau > 0$ from the augmented-Lagrangian penalty $\rho > 0$ along
  `dpp2GenState` with $\bar{c}_\theta > \kappa_{\mathbf{G}}(1 + 4\gamma)$ restores positive dual
  damping $\xi_3 > 0$ and primal damping $\xi_1 > 0$, yielding `lyapunovV_dpp2GenState_succ_sub_le`
  and `lyapunovV_dpp2GenState_noiseless_succ_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace
open scoped Matrix RealInnerProductSpace

/-! ### 1. Inner-Product and Spectral Quadratic-Form Helpers -/

section Helpers

private lemma young_inner_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) (u v : E) :
    ⟪u, v⟫ ≤ (1 / (2 * η)) * ‖u‖ ^ 2 + (η / 2) * ‖v‖ ^ 2 := by
  have hcs := real_inner_le_norm u v
  have hsq : 0 ≤ (‖u‖ - η * ‖v‖) ^ 2 / (2 * η) := div_nonneg (sq_nonneg _) (by positivity)
  have hrew : (‖u‖ - η * ‖v‖) ^ 2 / (2 * η) =
      (1 / (2 * η)) * ‖u‖ ^ 2 + (η / 2) * ‖v‖ ^ 2 - ‖u‖ * ‖v‖ := by
    field_simp [hη.ne']; ring
  linarith

private lemma mul_inner_le_div_two {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) (a b : ℝ) (u v : E) :
    (a * b) * ⟪u, v⟫ ≤ (a ^ 2 / (2 * η)) * ‖u‖ ^ 2 + (η * b ^ 2 / 2) * ‖v‖ ^ 2 := by
  have hy := young_inner_le hη (a • u) (b • v)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hy
  calc (a * b) * ⟪u, v⟫
      = a * (b * ⟪u, v⟫) := by ring
    _ ≤ (1 / (2 * η)) * (a ^ 2 * ‖u‖ ^ 2) + (η / 2) * (b ^ 2 * ‖v‖ ^ 2) := hy
    _ = (a ^ 2 / (2 * η)) * ‖u‖ ^ 2 + (η * b ^ 2 / 2) * ‖v‖ ^ 2 := by ring

private lemma neg_mul_inner_le_div_two {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η : ℝ} (hη : 0 < η) (a b : ℝ) (u v : E) :
    -(a * b) * ⟪u, v⟫ ≤ (a ^ 2 / (2 * η)) * ‖u‖ ^ 2 + (η * b ^ 2 / 2) * ‖v‖ ^ 2 := by
  have h := mul_inner_le_div_two hη (-a) b u v
  rwa [neg_mul, neg_sq] at h

private lemma mul_inner_le_of_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η a b Au Av : ℝ} (hη : 0 < η) {u v : E} (hu : ‖u‖ ^ 2 ≤ Au) (hv : ‖v‖ ^ 2 ≤ Av) :
    (a * b) * ⟪u, v⟫ ≤ (a ^ 2 / (2 * η)) * Au + (η * b ^ 2 / 2) * Av := by
  have h := mul_inner_le_div_two hη a b u v
  have h1 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a ^ 2 / (2 * η))
  have h2 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ η * b ^ 2 / 2)
  linarith

private lemma neg_mul_inner_le_of_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η a b Au Av : ℝ} (hη : 0 < η) {u v : E}
    (hu : ‖u‖ ^ 2 ≤ Au) (hv : ‖v‖ ^ 2 ≤ Av) :
    -(a * b) * ⟪u, v⟫ ≤ (a ^ 2 / (2 * η)) * Au + (η * b ^ 2 / 2) * Av := by
  simpa [neg_mul, neg_sq] using mul_inner_le_of_sq hη (a := -a) (b := b) hu hv

private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hnn := sq_nonneg ‖u - v‖
  rw [norm_sub_sq_real] at hnn
  rw [norm_add_sq_real]
  linarith

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) : ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h1 := sq_nonneg ‖u - v‖
  have h2 := sq_nonneg ‖u - w‖
  have h3 := sq_nonneg ‖v - w‖
  rw [norm_sub_sq_real] at h1 h2 h3
  rw [norm_add_sq_real (u + v) w, norm_add_sq_real u v, inner_add_left]
  linarith

private lemma isSymmetric_of_isSymm {N d : ℕ} {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hM : M.IsSymm) : M.toEuclideanLin.IsSymmetric := by
  refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM

private lemma mul_toEuclideanLin {N d : ℕ} (A B : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma quadFormNormSq_add_sub_symm {N d : ℕ} {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hM : M.IsSymm) (u v : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq M (u + v) - quadFormNormSq M u =
      2 * ⟪M.toEuclideanLin u, v⟫ + quadFormNormSq M v := by
  have hsymm := isSymmetric_of_isSymm hM
  rw [quadFormNormSq_def, quadFormNormSq_def, quadFormNormSq_def, map_add, inner_add_left,
    inner_add_right, inner_add_right, ← hsymm u v, real_inner_comm v (M.toEuclideanLin u)]
  ring

private lemma norm_mul_weightMatrixG_sq {N d : ℕ}
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(L * weightMatrixG L α β).toEuclideanLin x‖ ^ 2 =
      quadFormNormSq (L ^ 2 * (weightMatrixG L α β) ^ 2) x := by
  have hprod : (L * weightMatrixG L α β) * (L * weightMatrixG L α β) =
      L ^ 2 * (weightMatrixG L α β) ^ 2 := by
    calc (L * weightMatrixG L α β) * (L * weightMatrixG L α β)
        = L * (weightMatrixG L α β * L) * weightMatrixG L α β := by simp [mul_assoc]
      _ = L * (L * weightMatrixG L α β) * weightMatrixG L α β := by
          rw [weightMatrixG_mul_comm_self]
      _ = L ^ 2 * (weightMatrixG L α β) ^ 2 := by simp [sq, mul_assoc]
  rw [← quadFormNormSq_mul_self_of_isSymm (isSymm_mul_weightMatrixG hL α β), hprod]

private lemma norm_pinvQ_mul_weightMatrixG_sq {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(pinvQ L * weightMatrixG L α β).toEuclideanLin x‖ ^ 2 =
      quadFormNormSq ((pinvQ L) ^ 2 * (weightMatrixG L α β) ^ 2) x := by
  have hprod : (pinvQ L * weightMatrixG L α β) * (pinvQ L * weightMatrixG L α β) =
      (pinvQ L) ^ 2 * (weightMatrixG L α β) ^ 2 := by
    calc (pinvQ L * weightMatrixG L α β) * (pinvQ L * weightMatrixG L α β)
        = pinvQ L * (weightMatrixG L α β * pinvQ L) * weightMatrixG L α β := by simp [mul_assoc]
      _ = pinvQ L * (pinvQ L * weightMatrixG L α β) * weightMatrixG L α β := by
          rw [← pinvQ_mul_weightMatrixG_comm hL]
      _ = (pinvQ L) ^ 2 * (weightMatrixG L α β) ^ 2 := by simp [sq, mul_assoc]
  rw [← quadFormNormSq_mul_self_of_isSymm (isSymm_pinvQ_mul_weightMatrixG hL α β), hprod]

private lemma norm_projK_sub_rho_LG_sq {N d : ℕ}
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (ρ α β : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(projK N d).toEuclideanLin z - ρ • (L * weightMatrixG L α β).toEuclideanLin z‖ ^ 2 =
      ‖(projK N d).toEuclideanLin z‖ ^ 2 - 2 * ρ * quadFormNormSq (L * weightMatrixG L α β) z +
        ρ ^ 2 * quadFormNormSq (L ^ 2 * (weightMatrixG L α β) ^ 2) z := by
  have hsymmK := isSymmetric_of_isSymm (projK_isSymm N d)
  have hKLG : projK N d * (L * weightMatrixG L α β) = L * weightMatrixG L α β := by
    rw [← mul_assoc, hL.projK_mul]
  have hinner : ⟪(projK N d).toEuclideanLin z, (L * weightMatrixG L α β).toEuclideanLin z⟫ =
      quadFormNormSq (L * weightMatrixG L α β) z := by
    rw [hsymmK, ← mul_toEuclideanLin, hKLG, quadFormNormSq_def]
  rw [norm_sub_sq_real, real_inner_smul_right, hinner, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_mul_weightMatrixG_sq hL]
  ring

private lemma norm_projK_sub_rho_LG_sq_le {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {ρ α β : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α) (hρ : 0 ≤ ρ)
    (hρg : ρ * lambdaMaxL L * lambdaMaxG L α β ≤ 1)
    (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(projK N d).toEuclideanLin z - ρ • (L * weightMatrixG L α β).toEuclideanLin z‖ ^ 2 ≤
      ‖(projK N d).toEuclideanLin z‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  rw [norm_projK_sub_rho_LG_sq hL]
  have hLG_nn : 0 ≤ quadFormNormSq (L * weightMatrixG L α β) z :=
    (mul_nonneg (mul_nonneg (hL.lambdaMinPosL_pos hN hd).le (lambdaMinG_pos hβα).le)
      (sq_nonneg _)).trans (lambdaMinPosL_mul_lambdaMinG_le_quadFormNormSq hN hd hL hβ hβα z)
  have hL2G2 := quadFormNormSq_sq_mul_sq_weightMatrixG_le_mul hN hd hL hβ hβα z
  have h1 : ρ ^ 2 * quadFormNormSq (L ^ 2 * (weightMatrixG L α β) ^ 2) z ≤
      ρ ^ 2 * (lambdaMaxL L * lambdaMaxG L α β * quadFormNormSq (L * weightMatrixG L α β) z) :=
    mul_le_mul_of_nonneg_left hL2G2 (sq_nonneg ρ)
  have h2 : ρ * (ρ * lambdaMaxL L * lambdaMaxG L α β) ≤ 2 * ρ := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hLG_nn
  linarith [show ρ ^ 2 * (lambdaMaxL L * lambdaMaxG L α β *
      quadFormNormSq (L * weightMatrixG L α β) z) =
    ρ * (ρ * lambdaMaxL L * lambdaMaxG L α β) * quadFormNormSq (L * weightMatrixG L α β) z by ring]

private lemma norm_L_sq_le {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖L.toEuclideanLin z‖ ^ 2 ≤ (lambdaMaxL L) ^ 2 * ‖(projK N d).toEuclideanLin z‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (hL.norm_toEuclideanLin_le_lambdaMaxL_mul_norm_projK hN hd z) 2
  rwa [mul_pow] at h

private lemma norm_L_sq_le_norm_sq {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖L.toEuclideanLin z‖ ^ 2 ≤ (lambdaMaxL L) ^ 2 * ‖z‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  exact (norm_L_sq_le hN hd hL z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le z) 2) (sq_nonneg _))

private lemma projK_dpp2ReducedState_succ_fst {N d : ℕ}
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ τ α β : ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
    let q_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).2
    let δg := gradient (stackedObjective f) x_k - gradAvgAtConsensus f x_k
    let s_k := dualGradVarS f x_k q_k
    (projK N d).toEuclideanLin (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1 =
      ((projK N d).toEuclideanLin x_k - ρ • (L * weightMatrixG L α β).toEuclideanLin x_k) -
        (weightMatrixG L α β * projK N d).toEuclideanLin (δg + s_k) +
        (((projK N d).toEuclideanLin (w k) -
            ρ • (L * weightMatrixG L α β).toEuclideanLin (w k)) +
          β • L.toEuclideanLin (e k)) := by
  dsimp only
  rw [dpp2ReducedState_succ_fst]
  set x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
  set q_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).2
  have hgs : gradient (stackedObjective f) x_k + q_k =
      (gradient (stackedObjective f) x_k - gradAvgAtConsensus f x_k) + dualGradVarS f x_k q_k := by
    rw [dualGradVarS_def]; abel
  have hKG : ∀ z, (projK N d).toEuclideanLin ((weightMatrixG L α β).toEuclideanLin z) =
      (weightMatrixG L α β * projK N d).toEuclideanLin z := fun z ↦ by
    rw [← mul_toEuclideanLin, projK_mul_weightMatrixG_comm hL]
  have hKL : ∀ z,
      (projK N d).toEuclideanLin (L.toEuclideanLin z) = L.toEuclideanLin z := fun z ↦ by
    rw [← mul_toEuclideanLin, hL.projK_mul]
  have hGKL : ∀ z,
      (weightMatrixG L α β * projK N d).toEuclideanLin (L.toEuclideanLin z) =
        (L * weightMatrixG L α β).toEuclideanLin z := fun z ↦ by
    rw [← mul_toEuclideanLin, mul_assoc, hL.projK_mul, weightMatrixG_mul_comm_self]
  simp only [hgs, map_add, map_sub, map_smul, smul_add, hKG, hKL]
  simp only [hGKL]
  abel

private lemma dualGradVarS_dpp2ReducedState_succ {N d : ℕ}
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ τ α β : ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let s := dpp2ReducedState f L ρ τ α β w e x₀ k
    let s_next := dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)
    dualGradVarS f s_next.1 s_next.2 =
      dualGradVarS f s.1 s.2 + τ • L.toEuclideanLin s.1 +
        (τ • L.toEuclideanLin (w k) + (gradAvgAtConsensus f s_next.1 - gradAvgAtConsensus f s.1)) :=
  by
  dsimp only
  rw [dualGradVarS_def, dualGradVarS_def, dpp2ReducedState_succ_snd, map_add, smul_add]
  abel

private lemma norm_noise_etaK_sq_le {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {ρ α β : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α) (hρ : 0 ≤ ρ)
    (hρg : ρ * lambdaMaxL L * lambdaMaxG L α β ≤ 1)
    (w_k e_k : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖((projK N d).toEuclideanLin w_k - ρ • (L * weightMatrixG L α β).toEuclideanLin w_k) +
        β • L.toEuclideanLin e_k‖ ^ 2 ≤
      2 * ‖w_k‖ ^ 2 + 2 * β ^ 2 * (lambdaMaxL L) ^ 2 * ‖e_k‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have h1 := norm_add_sq_le_two
    ((projK N d).toEuclideanLin w_k - ρ • (L * weightMatrixG L α β).toEuclideanLin w_k)
    (β • L.toEuclideanLin e_k)
  have hw1 := (norm_projK_sub_rho_LG_sq_le hN hd hL hβ hβα hρ hρg w_k).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le w_k) 2)
  have he1 : ‖β • L.toEuclideanLin e_k‖ ^ 2 ≤ β ^ 2 * (lambdaMaxL L) ^ 2 * ‖e_k‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_L_sq_le_norm_sq hN hd hL e_k) (sq_nonneg β)).trans_eq
      (by ring)
  linarith

private lemma norm_deltaS_sq_le {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (ρ τ α β : ℝ) (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
    let x_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1
    ‖τ • L.toEuclideanLin (w k) + (gradAvgAtConsensus f x_next - gradAvgAtConsensus f x_k)‖ ^ 2 ≤
      (2 * τ ^ 2 * (lambdaMaxL L) ^ 2 + 4 * (maxSmoothness M) ^ 2) * ‖w k‖ ^ 2 +
        4 * (maxSmoothness M) ^ 2 * α ^ 2 *
          ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)‖ ^ 2 := by
  dsimp only
  have hpara := norm_add_sq_le_two (τ • L.toEuclideanLin (w k))
    (gradAvgAtConsensus f (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1 -
      gradAvgAtConsensus f (dpp2ReducedState f L ρ τ α β w e x₀ k).1)
  have hLw : ‖τ • L.toEuclideanLin (w k)‖ ^ 2 ≤ τ ^ 2 * (lambdaMaxL L) ^ 2 * ‖w k‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_L_sq_le_norm_sq hN hd hL (w k)) (sq_nonneg τ)).trans_eq
      (by ring)
  have hΔga := norm_gradAvgAtConsensus_dpp2ReducedState_sub_sq_le hf hL ρ τ α β w e x₀ k
  linarith

private lemma quadFormNormSq_L2G2_le {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α) (hgBar : lambdaMaxG L α β = gBar)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq (L ^ 2 * (weightMatrixG L α β) ^ 2) x ≤
      (lambdaMaxL L) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hlMax_pos : 0 < lambdaMaxL L := hL.lambdaMaxL_pos hN hd
  have h1 := quadFormNormSq_sq_mul_sq_weightMatrixG_le_mul hN hd hL hβ hβα x
  have h2 := quadFormNormSq_mul_weightMatrixG_le hN hd hL hβ hβα x
  rw [hgBar] at h1 h2
  calc quadFormNormSq (L ^ 2 * (weightMatrixG L α β) ^ 2) x
      ≤ lambdaMaxL L * gBar * quadFormNormSq (L * weightMatrixG L α β) x := h1
    _ ≤ lambdaMaxL L * gBar * (lambdaMaxL L * gBar * ‖(projK N d).toEuclideanLin x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (lambdaMaxL L) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by ring

private lemma norm_GK_gradDiff_sq_le {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α) (hgBar : lambdaMaxG L α β = gBar)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(weightMatrixG L α β * projK N d).toEuclideanLin
        (gradient (stackedObjective f) x - gradAvgAtConsensus f x)‖ ^ 2 ≤
      (maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  set δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_weightMatrixG_mul_projK_le hN hd hL hβ hβα δg) 2
  rw [mul_pow, hgBar] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le δg) 2
  have h3 : ‖δg‖ ^ 2 ≤ (maxSmoothness M) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
    rw [norm_sub_rev, ← quadFormNormSq_projK x]
    exact norm_gradAvgAtConsensus_sub_grad_sq_le hf x
  calc ‖(weightMatrixG L α β * projK N d).toEuclideanLin δg‖ ^ 2
      ≤ gBar ^ 2 * ‖(projK N d).toEuclideanLin δg‖ ^ 2 := h1
    _ ≤ gBar ^ 2 * ‖δg‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg gBar)
    _ ≤ gBar ^ 2 * ((maxSmoothness M) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg gBar)
    _ = (maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by ring

private lemma norm_GK_sq_le {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (s : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(weightMatrixG L α β * projK N d).toEuclideanLin s‖ ^ 2 ≤
      gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_weightMatrixG_mul_projK_le hN hd hL hβ hβα s) 2
  rwa [mul_pow, hgBar] at h1

private lemma term1_Ax_diff {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {ρ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    (1 / 2 : ℝ) * ‖(projK N d).toEuclideanLin x -
          ρ • (L * weightMatrixG L α β).toEuclideanLin x‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤
      -ρ * quadFormNormSq (L * weightMatrixG L α β) x +
        (1 / 2 : ℝ) * ρ ^ 2 * (lambdaMaxL L) ^ 2 * gBar ^ 2 *
          ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have hL2G2 := quadFormNormSq_L2G2_le hN hd hL hβ hβα hgBar x
  rw [norm_projK_sub_rho_LG_sq hL ρ α β x]
  have hmul := mul_le_mul_of_nonneg_left hL2G2 (by positivity : (0 : ℝ) ≤ (1 / 2) * ρ ^ 2)
  linarith [show (1 / 2 : ℝ) * ρ ^ 2 *
      ((lambdaMaxL L) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2) =
    (1 / 2 : ℝ) * ρ ^ 2 * (lambdaMaxL L) ^ 2 * gBar ^ 2 *
      ‖(projK N d).toEuclideanLin x‖ ^ 2 by ring]

private lemma term1_uG_exp {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {γ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ)
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) :
    let δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
    let s := dualGradVarS f x q
    (1 / 2 : ℝ) * ‖(weightMatrixG L α β * projK N d).toEuclideanLin (δg + s)‖ ^ 2 ≤
      (1 / 2 + 1 / (2 * γ)) * (maxSmoothness M) ^ 2 * gBar ^ 2 *
          ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (1 / 2 + γ / 2) * gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
  dsimp only
  set δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
  set s := dualGradVarS f x q
  have hGK_δg := norm_GK_gradDiff_sq_le hN hd hL hf hβ hβα hgBar x
  have hGK_s := norm_GK_sq_le hN hd hL hβ hβα hgBar s
  rw [map_add, norm_add_sq_real]
  have hy := young_inner_le hγ ((weightMatrixG L α β * projK N d).toEuclideanLin δg)
    ((weightMatrixG L α β * projK N d).toEuclideanLin s)
  have hm1 := mul_le_mul_of_nonneg_left hGK_δg (by positivity : (0 : ℝ) ≤ 1 / 2 + 1 / (2 * γ))
  have hm2 := mul_le_mul_of_nonneg_left hGK_s (by positivity : (0 : ℝ) ≤ 1 / 2 + γ / 2)
  linarith [show (1 / 2 + 1 / (2 * γ)) *
      ((maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2) =
    (1 / 2 + 1 / (2 * γ)) * (maxSmoothness M) ^ 2 * gBar ^ 2 *
      ‖(projK N d).toEuclideanLin x‖ ^ 2 by ring,
    show (1 / 2 + γ / 2) * (gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2) =
      (1 / 2 + γ / 2) * gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2 by ring]

private lemma term1_Ax_uG {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {γ ρ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1)
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) :
    let δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x;
    let s := dualGradVarS f x q;
    let A_x := (projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x;
    let u_G := (weightMatrixG L α β * projK N d).toEuclideanLin (δg + s);
    -⟪A_x, u_G⟫ ≤
      -⟪x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        ((1 / 2 + (maxSmoothness M) ^ 2 / 2) * gBar +
          (1 / (2 * γ)) * ρ ^ 2 * (lambdaMaxL L) ^ 2 * gBar ^ 2) *
          ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (γ / 2) * gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
  dsimp only
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  set δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
  set s := dualGradVarS f x q
  set A_x := (projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x
  have hAx_le := norm_projK_sub_rho_LG_sq_le hN hd hL hβ hβα hρ (hgBar ▸ hρgBar) x
  have hL2G2 := quadFormNormSq_L2G2_le hN hd hL hβ hβα hgBar x
  have hGK_δg := norm_GK_gradDiff_sq_le hN hd hL hf hβ hβα hgBar x
  have hGK_s := norm_GK_sq_le hN hd hL hβ hβα hgBar s
  have hKx_GKs : ⟪(projK N d).toEuclideanLin x,
      (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ =
      ⟪x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ := by
    have hsymmK := isSymmetric_of_isSymm (projK_isSymm N d)
    rw [hsymmK, ← mul_toEuclideanLin, ← mul_assoc, projK_mul_weightMatrixG_comm hL, mul_assoc,
      projK_mul_projK]
  have hsplit : -⟪A_x, (weightMatrixG L α β * projK N d).toEuclideanLin (δg + s)⟫ =
      -(1 * 1) * ⟪A_x, (weightMatrixG L α β * projK N d).toEuclideanLin δg⟫ -
        ⟪x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        (ρ * 1) * ⟪(L * weightMatrixG L α β).toEuclideanLin x,
          (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ := by
    simp only [A_x, map_add, inner_add_right, inner_sub_left, real_inner_smul_left]
    rw [hKx_GKs]; ring
  rw [hsplit]
  have hy1 := neg_mul_inner_le_div_two (by positivity : 0 < 1 / gBar) 1 1 A_x
    ((weightMatrixG L α β * projK N d).toEuclideanLin δg)
  have h1a : (1 ^ 2 / (2 * (1 / gBar))) * ‖A_x‖ ^ 2 ≤
      (gBar / 2) * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
    rw [show (1 : ℝ) ^ 2 / (2 * (1 / gBar)) = gBar / 2 by field_simp [hgBar_pos.ne']]
    exact mul_le_mul_of_nonneg_left hAx_le (by positivity)
  have h1b : ((1 / gBar) * 1 ^ 2 / 2) *
      ‖(weightMatrixG L α β * projK N d).toEuclideanLin δg‖ ^ 2 ≤
      ((maxSmoothness M) ^ 2 / 2) * gBar * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
    calc ((1 / gBar) * 1 ^ 2 / 2) *
          ‖(weightMatrixG L α β * projK N d).toEuclideanLin δg‖ ^ 2
        ≤ ((1 / gBar) * 1 ^ 2 / 2) *
            ((maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hGK_δg (by positivity)
      _ = ((maxSmoothness M) ^ 2 / 2) * gBar * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
          field_simp [hgBar_pos.ne']
  have hy2 := mul_inner_le_div_two hγ ρ 1 ((L * weightMatrixG L α β).toEuclideanLin x)
    ((weightMatrixG L α β * projK N d).toEuclideanLin s)
  have h2a : (ρ ^ 2 / (2 * γ)) * ‖(L * weightMatrixG L α β).toEuclideanLin x‖ ^ 2 ≤
      (1 / (2 * γ)) * ρ ^ 2 * (lambdaMaxL L) ^ 2 * gBar ^ 2 *
        ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
    rw [norm_mul_weightMatrixG_sq hL]
    exact (mul_le_mul_of_nonneg_left hL2G2 (by positivity)).trans_eq (by ring)
  have h2b : (γ * 1 ^ 2 / 2) * ‖(weightMatrixG L α β * projK N d).toEuclideanLin s‖ ^ 2 ≤
      (γ / 2) * gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hGK_s (by positivity)).trans_eq (by ring)
  linarith

private lemma term1_Ax_eta {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {ρ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hρ : 0 ≤ ρ)
    (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1)
    (x η_K : EuclideanSpace ℝ (Fin N × Fin d)) :
    ⟪(projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x, η_K⟫ ≤
      gBar * ‖(projK N d).toEuclideanLin x‖ ^ 2 + (1 / (4 * gBar)) * ‖η_K‖ ^ 2 := by
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hAx_le := norm_projK_sub_rho_LG_sq_le hN hd hL hβ hβα hρ (hgBar ▸ hρgBar) x
  have hy := mul_inner_le_div_two (by positivity : 0 < 1 / (2 * gBar)) 1 1
    ((projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x) η_K
  rw [show (1 : ℝ) * 1 = 1 by ring, one_mul,
    show (1 / (2 * gBar)) * (1 : ℝ) ^ 2 / 2 = 1 / (4 * gBar) by ring] at hy
  have ha : (1 ^ 2 / (2 * (1 / (2 * gBar)))) *
      ‖(projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x‖ ^ 2 ≤
      gBar * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
    rw [show (1 : ℝ) ^ 2 / (2 * (1 / (2 * gBar))) = gBar by field_simp [hgBar_pos.ne']]
    exact mul_le_mul_of_nonneg_left hAx_le hgBar_pos.le
  linarith

private lemma term1_uG_eta {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hgBar_le_one : gBar ≤ 1)
    (x q η_K : EuclideanSpace ℝ (Fin N × Fin d)) :
    let δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x;
    let s := dualGradVarS f x q;
    -⟪(weightMatrixG L α β * projK N d).toEuclideanLin (δg + s), η_K⟫ ≤
      2 * (maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        2 * gBar ^ 3 * ‖(projK N d).toEuclideanLin s‖ ^ 2 + (1 / (4 * gBar)) * ‖η_K‖ ^ 2 := by
  dsimp only
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  set δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
  set s := dualGradVarS f x q
  set u_G := (weightMatrixG L α β * projK N d).toEuclideanLin (δg + s)
  have huG_norm : ‖u_G‖ ^ 2 ≤
      2 * (maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
    have hGK_δg := norm_GK_gradDiff_sq_le hN hd hL hf hβ hβα hgBar x
    have hGK_s := norm_GK_sq_le hN hd hL hβ hβα hgBar s
    have hsplit : u_G = (weightMatrixG L α β * projK N d).toEuclideanLin δg +
        (weightMatrixG L α β * projK N d).toEuclideanLin s := map_add _ _ _
    rw [hsplit]
    linarith [norm_add_sq_le_two ((weightMatrixG L α β * projK N d).toEuclideanLin δg)
      ((weightMatrixG L α β * projK N d).toEuclideanLin s)]
  have hy := neg_mul_inner_le_div_two (by positivity : 0 < 1 / (2 * gBar)) 1 1 u_G η_K
  rw [show -((1 : ℝ) * 1) = -1 by ring, neg_one_mul,
    show (1 / (2 * gBar)) * (1 : ℝ) ^ 2 / 2 = 1 / (4 * gBar) by ring] at hy
  have ha : (1 ^ 2 / (2 * (1 / (2 * gBar)))) * ‖u_G‖ ^ 2 ≤
      2 * (maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        2 * gBar ^ 3 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
    rw [show (1 : ℝ) ^ 2 / (2 * (1 / (2 * gBar))) = gBar by field_simp [hgBar_pos.ne']]
    have hm := mul_le_mul_of_nonneg_left huG_norm hgBar_pos.le
    have hg3 : gBar ^ 3 ≤ gBar ^ 2 := by nlinarith [sq_nonneg gBar]
    have hM_mul := mul_le_mul_of_nonneg_left hg3
      (by positivity : (0 : ℝ) ≤ 2 * (maxSmoothness M) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2)
    calc gBar * ‖u_G‖ ^ 2
        ≤ gBar * (2 * (maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
            2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin s‖ ^ 2) := hm
      _ = 2 * (maxSmoothness M) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 * gBar ^ 3 +
            2 * gBar ^ 3 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by ring
      _ ≤ 2 * (maxSmoothness M) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 * gBar ^ 2 +
            2 * gBar ^ 3 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := add_le_add_left hM_mul _
      _ = 2 * (maxSmoothness M) ^ 2 * gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
            2 * gBar ^ 3 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by ring
  linarith

private lemma term1_arith {ax2 uG2 η2 nx ns qLG xGKs neg_AxuG Axη neg_uGη : ℝ}
    {γ ρ lMax MBar gBar : ℝ} (hγ : γ ≠ 0) (hgBar : gBar ≠ 0)
    (h1 : (1 / 2 : ℝ) * ax2 - (1 / 2 : ℝ) * nx ≤
      -ρ * qLG + (1 / 2 : ℝ) * ρ ^ 2 * lMax ^ 2 * gBar ^ 2 * nx)
    (h2 : (1 / 2 : ℝ) * uG2 ≤
      (1 / 2 + 1 / (2 * γ)) * MBar ^ 2 * gBar ^ 2 * nx + (1 / 2 + γ / 2) * gBar ^ 2 * ns)
    (h3 : neg_AxuG ≤
      -xGKs + ((1 / 2 + MBar ^ 2 / 2) * gBar + (1 / (2 * γ)) * ρ ^ 2 * lMax ^ 2 * gBar ^ 2) * nx +
        (γ / 2) * gBar ^ 2 * ns)
    (h4 : Axη ≤ gBar * nx + (1 / (4 * gBar)) * η2)
    (h5 : neg_uGη ≤ 2 * MBar ^ 2 * gBar ^ 2 * nx + 2 * gBar ^ 3 * ns + (1 / (4 * gBar)) * η2) :
    (1 / 2 : ℝ) * ax2 + (1 / 2 : ℝ) * uG2 + (1 / 2 : ℝ) * η2 + neg_AxuG + Axη + neg_uGη -
        (1 / 2 : ℝ) * nx ≤
      -ρ * qLG - xGKs +
        ((3 / 2 + MBar ^ 2 / 2) * gBar +
          ((1 / 2) * (1 + 1 / γ) * ρ ^ 2 * lMax ^ 2 + (5 / 2 + 1 / (2 * γ)) * MBar ^ 2) *
            gBar ^ 2) * nx +
        ((1 / 2 + γ) * gBar ^ 2 + 2 * gBar ^ 3) * ns + (1 / 2 + 1 / (2 * gBar)) * η2 := by
  have hsum : (1 / 2 : ℝ) * ax2 + (1 / 2 : ℝ) * uG2 + (1 / 2 : ℝ) * η2 + neg_AxuG + Axη +
      neg_uGη - (1 / 2 : ℝ) * nx ≤
      (-ρ * qLG + (1 / 2 : ℝ) * ρ ^ 2 * lMax ^ 2 * gBar ^ 2 * nx) +
      ((1 / 2 + 1 / (2 * γ)) * MBar ^ 2 * gBar ^ 2 * nx + (1 / 2 + γ / 2) * gBar ^ 2 * ns) +
      (1 / 2 : ℝ) * η2 +
      (-xGKs + ((1 / 2 + MBar ^ 2 / 2) * gBar + (1 / (2 * γ)) * ρ ^ 2 * lMax ^ 2 * gBar ^ 2) * nx +
        (γ / 2) * gBar ^ 2 * ns) +
      (gBar * nx + (1 / (4 * gBar)) * η2) +
      (2 * MBar ^ 2 * gBar ^ 2 * nx + 2 * gBar ^ 3 * ns + (1 / (4 * gBar)) * η2) := by linarith
  refine hsum.trans_eq ?_
  field_simp [hγ, hgBar]; ring

private lemma term1_bound_vec {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {γ ρ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hgBar_le_one : gBar ≤ 1) (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1)
    (x q η_K x' : EuclideanSpace ℝ (Fin N × Fin d))
    (hKx' : (projK N d).toEuclideanLin x' =
      ((projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x) -
        (weightMatrixG L α β * projK N d).toEuclideanLin
          ((gradient (stackedObjective f) x - gradAvgAtConsensus f x) + dualGradVarS f x q) +
        η_K) :
    (1 / 2 : ℝ) * quadFormNormSq (projK N d) x' -
        (1 / 2 : ℝ) * quadFormNormSq (projK N d) x ≤
      -ρ * quadFormNormSq (L * weightMatrixG L α β) x -
        ⟪x, (weightMatrixG L α β * projK N d).toEuclideanLin (dualGradVarS f x q)⟫ +
        ((3 / 2 + (maxSmoothness M) ^ 2 / 2) * gBar +
          ((1 / 2) * (1 + 1 / γ) * ρ ^ 2 * (lambdaMaxL L) ^ 2 +
            (5 / 2 + 1 / (2 * γ)) * (maxSmoothness M) ^ 2) * gBar ^ 2) *
          ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        ((1 / 2 + γ) * gBar ^ 2 + 2 * gBar ^ 3) *
          ‖(projK N d).toEuclideanLin (dualGradVarS f x q)‖ ^ 2 +
        (1 / 2 + 1 / (2 * gBar)) * ‖η_K‖ ^ 2 := by
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  set δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
  set s := dualGradVarS f x q
  set A_x := (projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x
  set u_G := (weightMatrixG L α β * projK N d).toEuclideanLin (δg + s)
  have hexp : (1 / 2 : ℝ) * ‖A_x - u_G + η_K‖ ^ 2 =
      (1 / 2 : ℝ) * ‖A_x‖ ^ 2 + (1 / 2 : ℝ) * ‖u_G‖ ^ 2 + (1 / 2 : ℝ) * ‖η_K‖ ^ 2 +
        (-⟪A_x, u_G⟫) + ⟪A_x, η_K⟫ + (-⟪u_G, η_K⟫) := by
    rw [norm_add_sq_real (A_x - u_G) η_K, inner_sub_left A_x u_G η_K, norm_sub_sq_real A_x u_G]
    ring
  rw [quadFormNormSq_projK, quadFormNormSq_projK, hKx', hexp]
  exact term1_arith hγ.ne' hgBar_pos.ne'
    (term1_Ax_diff hN hd hL hβ hβα hgBar x)
    (term1_uG_exp hN hd hL hf hβ hβα hgBar hγ x q)
    (term1_Ax_uG hN hd hL hf hβ hβα hgBar hγ hρ hρgBar x q)
    (term1_Ax_eta hN hd hL hβ hβα hgBar hρ hρgBar x η_K)
    (term1_uG_eta hN hd hL hf hβ hβα hgBar hgBar_le_one x q η_K)

private lemma term4_bound {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_α ρ τ α β gBar : ℝ} (hα_pos : 0 < α) (hα : α = c_α * gBar)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
    let x_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1
    (globalObjective f (consensusAvg x_next) - optValue f) -
        (globalObjective f (consensusAvg x_k) - optValue f) ≤
      (c_α * (maxSmoothness M) ^ 2 / 2) * gBar * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 -
        α * (1 / 4 - maxSmoothness M * α) *
          ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)‖ ^ 2 -
        (α / 8) * ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f x_k)‖ ^ 2 +
        (2 / α + maxSmoothness M) * ‖w k‖ ^ 2 := by
  dsimp only
  set x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
  set x_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1
  set Jg := (projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)
  set Jga := (projJ N d).toEuclideanLin (gradAvgAtConsensus f x_k)
  set Jw := (projJ N d).toEuclideanLin (w k)
  have hMBar_nn : 0 ≤ maxSmoothness M := maxSmoothness_nonneg hf
  have hdiff_eq : (globalObjective f (consensusAvg x_next) - optValue f) -
      (globalObjective f (consensusAvg x_k) - optValue f) =
      stackedObjective f ((projJ N d).toEuclideanLin x_next) -
        stackedObjective f ((projJ N d).toEuclideanLin x_k) := by
    rw [stackedObjective_projJ, stackedObjective_projJ]; ring
  have hdesc := (hasLipschitzGrad_stackedObjective hf).apply_le_add_inner_add_div_norm_sq
    ((projJ N d).toEuclideanLin x_k) ((projJ N d).toEuclideanLin x_next)
  rw [← gradAvgAtConsensus_def, ← map_sub (projJ N d).toEuclideanLin,
    projJ_dpp2ReducedState_sub hL] at hdesc
  have hsymmJ := isSymmetric_of_isSymm (projJ_isSymm N d)
  have hJ_inner : ⟪gradAvgAtConsensus f x_k, -α • Jg + Jw⟫ =
      -α * ⟪Jga, Jg⟫ + ⟪Jga, Jw⟫ := by
    have h1 : ⟪gradAvgAtConsensus f x_k, Jg⟫ = ⟪Jga, Jg⟫ := by
      dsimp only [Jg, Jga]
      conv_lhs => rw [← projJ_mul_projJ N d, mul_toEuclideanLin, ← hsymmJ]
    have h2 : ⟪gradAvgAtConsensus f x_k, Jw⟫ = ⟪Jga, Jw⟫ := by
      dsimp only [Jw, Jga]
      conv_lhs => rw [← projJ_mul_projJ N d, mul_toEuclideanLin, ← hsymmJ]
    rw [inner_add_right, real_inner_smul_right, h1, h2]
  have hpol : -α * ⟪Jga, Jg⟫ =
      -(α / 2) * ‖Jg‖ ^ 2 - (α / 2) * ‖Jga‖ ^ 2 + (α / 2) * ‖Jga - Jg‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  have hJdiff : (α / 2) * ‖Jga - Jg‖ ^ 2 ≤
      (c_α * (maxSmoothness M) ^ 2 / 2) * gBar * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 := by
    have h1 : Jga - Jg =
        (projJ N d).toEuclideanLin (gradAvgAtConsensus f x_k - gradient (stackedObjective f) x_k) :=
      (map_sub _ _ _).symm
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (norm_projJ_gradAvgAtConsensus_sub_sq_le hf x_k)
      (by positivity : (0 : ℝ) ≤ α / 2)
    rw [quadFormNormSq_projK] at h2
    exact h2.trans_eq (by rw [hα]; ring)
  have hy_w : ⟪Jga, Jw⟫ ≤ (α / 8) * ‖Jga‖ ^ 2 + (2 / α) * ‖w k‖ ^ 2 := by
    have hy := mul_inner_le_div_two (by positivity : 0 < 4 / α) 1 1 Jga Jw
    rw [show (1 : ℝ) * 1 = 1 by ring, one_mul,
      show (1 : ℝ) ^ 2 / (2 * (4 / α)) = α / 8 by field_simp [hα_pos.ne']; ring,
      show (4 / α) * (1 : ℝ) ^ 2 / 2 = 2 / α by ring] at hy
    have hJw : ‖Jw‖ ^ 2 ≤ ‖w k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_projJ_le (w k)) 2
    have h2α := mul_le_mul_of_nonneg_left hJw (by positivity : (0 : ℝ) ≤ 2 / α)
    linarith
  have hquad_step : (maxSmoothness M / 2) * ‖-α • Jg + Jw‖ ^ 2 ≤
      maxSmoothness M * α ^ 2 * ‖Jg‖ ^ 2 + maxSmoothness M * ‖w k‖ ^ 2 := by
    have hp := norm_add_sq_le_two (-α • Jg) Jw
    have hn1 : ‖-α • Jg‖ ^ 2 = α ^ 2 * ‖Jg‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    have hJw : ‖Jw‖ ^ 2 ≤ ‖w k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_projJ_le (w k)) 2
    have hsum : ‖-α • Jg + Jw‖ ^ 2 ≤ 2 * (α ^ 2 * ‖Jg‖ ^ 2) + 2 * ‖w k‖ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ maxSmoothness M / 2)).trans_eq
      (by ring)
  have hJg_loss : (α / 4) * ‖Jg‖ ^ 2 ≤ (α / 2) * ‖Jg‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hJga_loss : (α / 8) * ‖Jga‖ ^ 2 ≤ (3 * α / 8) * ‖Jga‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hdiff_eq]
  calc stackedObjective f ((projJ N d).toEuclideanLin x_next) -
          stackedObjective f ((projJ N d).toEuclideanLin x_k)
      ≤ ⟪gradAvgAtConsensus f x_k, -α • Jg + Jw⟫ +
          (maxSmoothness M / 2) * ‖-α • Jg + Jw‖ ^ 2 := by linarith [hdesc]
    _ = -α * ⟪Jga, Jg⟫ + ⟪Jga, Jw⟫ + (maxSmoothness M / 2) * ‖-α • Jg + Jw‖ ^ 2 := by rw [hJ_inner]
    _ ≤ (-(α / 4) * ‖Jg‖ ^ 2 - (3 * α / 8) * ‖Jga‖ ^ 2 +
            (c_α * (maxSmoothness M) ^ 2 / 2) * gBar * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 +
            (2 / α) * ‖w k‖ ^ 2) +
          (maxSmoothness M * α ^ 2 * ‖Jg‖ ^ 2 + maxSmoothness M * ‖w k‖ ^ 2) := by
        linarith [hpol, hJdiff, hy_w, hquad_step, hJg_loss]
    _ ≤ -(α / 4) * ‖Jg‖ ^ 2 + maxSmoothness M * α ^ 2 * ‖Jg‖ ^ 2 - (α / 8) * ‖Jga‖ ^ 2 +
          (c_α * (maxSmoothness M) ^ 2 / 2) * gBar * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 +
          (2 / α) * ‖w k‖ ^ 2 + maxSmoothness M * ‖w k‖ ^ 2 := by linarith [hJga_loss]
    _ = (c_α * (maxSmoothness M) ^ 2 / 2) * gBar * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 -
          α * (1 / 4 - maxSmoothness M * α) * ‖Jg‖ ^ 2 -
          (α / 8) * ‖Jga‖ ^ 2 + (2 / α + maxSmoothness M) * ‖w k‖ ^ 2 := by ring

private lemma lambdaMinG_eq_div_kappaG {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) :
    lambdaMinG L α β = gBar / kappaG L α β := by
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hgMin_pos : 0 < lambdaMinG L α β := lambdaMinG_pos hβα
  rw [kappaG_def, hgBar]
  field_simp [hgMin_pos.ne', hgBar_pos.ne']

private lemma G_mul_projK_mul_L {N d : ℕ}
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ) :
    (weightMatrixG L α β * projK N d) * L = L * weightMatrixG L α β := by
  rw [mul_assoc, hL.projK_mul, weightMatrixG_mul_comm_self]

private lemma L_mul_G_mul_projK {N d : ℕ}
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ) :
    L * (weightMatrixG L α β * projK N d) = L * weightMatrixG L α β := by
  rw [← mul_assoc, ← weightMatrixG_mul_comm_self, mul_assoc, hL.mul_projK,
    weightMatrixG_mul_comm_self]

private lemma Q_mul_G_mul_L {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ) :
    (pinvQ L * weightMatrixG L α β) * L = weightMatrixG L α β * projK N d := by
  rw [pinvQ_mul_weightMatrixG_comm hL, mul_assoc, hL.pinvQ_mul_self]

private lemma projK_mul_G_mul_projK {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ) :
    projK N d * (weightMatrixG L α β * projK N d) = weightMatrixG L α β * projK N d := by
  rw [← mul_assoc, projK_mul_weightMatrixG_comm hL, mul_assoc, projK_mul_projK]

private lemma quadFormNormSq_L2G_nonneg {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {α β : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    0 ≤ quadFormNormSq (L ^ 2 * weightMatrixG L α β) x := by
  have hmat : L ^ 2 * weightMatrixG L α β = L * (weightMatrixG L α β * L) := by
    rw [sq, mul_assoc, weightMatrixG_mul_comm_self]
  rw [quadFormNormSq_def, hmat, mul_toEuclideanLin, mul_toEuclideanLin,
    ← hL.isSymmetric_toEuclideanLin x _]
  exact quadFormNormSq_nonneg (posDef_weightMatrixG hN hd hL hβ hβα).posSemidef _

private lemma inner_LG_eq_inner_L_GKs {N d : ℕ}
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ)
    (x s : EuclideanSpace ℝ (Fin N × Fin d)) :
    ⟪(L * weightMatrixG L α β).toEuclideanLin x, s⟫ =
      ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ := by
  have hsymm := isSymmetric_of_isSymm (isSymm_weightMatrixG_mul_projK hL α β)
  rw [← G_mul_projK_mul_L hL α β, mul_toEuclideanLin, ← hsymm]

private lemma inner_GKs_projK_eq {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ)
    (s y : EuclideanSpace ℝ (Fin N × Fin d)) :
    ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, (projK N d).toEuclideanLin y⟫ =
      ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, y⟫ := by
  have hsymmK := isSymmetric_of_isSymm (projK_isSymm N d)
  rw [← hsymmK, ← mul_toEuclideanLin, projK_mul_G_mul_projK hL]

private lemma inner_GK_projK_eq {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ)
    (δg s : EuclideanSpace ℝ (Fin N × Fin d)) :
    ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, (projK N d).toEuclideanLin s⟫ =
      ⟪(projK N d).toEuclideanLin δg, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ := by
  have hsymmK := isSymmetric_of_isSymm (projK_isSymm N d)
  have hsymmGK := isSymmetric_of_isSymm (isSymm_weightMatrixG_mul_projK hL α β)
  have hGKK : weightMatrixG L α β * projK N d * projK N d =
      weightMatrixG L α β * projK N d := by rw [mul_assoc, projK_mul_projK]
  conv_lhs => rw [← hsymmK, ← mul_toEuclideanLin, projK_mul_G_mul_projK hL, ← hGKK,
    mul_toEuclideanLin, hsymmGK]

private lemma term2_eq {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {τ θ α β : ℝ} (hτ : 0 < τ)
    (x s δs s' : EuclideanSpace ℝ (Fin N × Fin d))
    (hs' : s' = s + τ • L.toEuclideanLin x + δs) :
    let A₂ := θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β)
    (1 / 2 : ℝ) * quadFormNormSq A₂ s' - (1 / 2 : ℝ) * quadFormNormSq A₂ s =
      ⟪x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        (1 / 2 : ℝ) * θ * τ ^ 2 * quadFormNormSq (L ^ 2 * weightMatrixG L α β) x +
        (1 / 2 : ℝ) * τ * quadFormNormSq (L * weightMatrixG L α β) x +
        τ * θ * ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        θ * ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, δs⟫ +
        τ⁻¹ * ⟪(pinvQ L * weightMatrixG L α β).toEuclideanLin s, δs⟫ +
        τ * θ * ⟪(L * weightMatrixG L α β).toEuclideanLin x, δs⟫ +
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin x, δs⟫ +
        (1 / 2 : ℝ) * quadFormNormSq A₂ δs := by
  dsimp only
  set A₂ := θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β)
  have hA₂ : A₂.IsSymm :=
    (isSymm_weightMatrixG_mul_projK hL α β).smul θ |>.add
      ((isSymm_pinvQ_mul_weightMatrixG hL α β).smul τ⁻¹)
  have hs'_grp : s' = s + (τ • L.toEuclideanLin x + δs) := by rw [hs', add_assoc]
  have hq1 := quadFormNormSq_add_sub_symm hA₂ s (τ • L.toEuclideanLin x + δs)
  have hq2 := quadFormNormSq_add_sub_symm hA₂ (τ • L.toEuclideanLin x) δs
  have hA₂_s : A₂.toEuclideanLin s =
      θ • (weightMatrixG L α β * projK N d).toEuclideanLin s +
        τ⁻¹ • (pinvQ L * weightMatrixG L α β).toEuclideanLin s := by
    simp [A₂]
  have hA₂_Lx : A₂.toEuclideanLin (τ • L.toEuclideanLin x) =
      (τ * θ) • (L * weightMatrixG L α β).toEuclideanLin x +
        (weightMatrixG L α β * projK N d).toEuclideanLin x := by
    rw [map_smul, ← mul_toEuclideanLin]
    simp only [A₂, add_mul, smul_mul_assoc, G_mul_projK_mul_L hL, Q_mul_G_mul_L hL]
    rw [map_add (Matrix.toLpLin 2 2), map_smul (Matrix.toLpLin 2 2),
      map_smul (Matrix.toLpLin 2 2), LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul,
      mul_comm τ θ]
  have hs_Lx : ⟪A₂.toEuclideanLin s, τ • L.toEuclideanLin x⟫ =
      τ * θ * ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        ⟪x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ := by
    have hsymm := isSymmetric_of_isSymm hA₂
    rw [hsymm s _, hA₂_Lx, inner_add_right, real_inner_smul_right,
      real_inner_comm ((L * weightMatrixG L α β).toEuclideanLin x) s,
      inner_LG_eq_inner_L_GKs hL α β x s,
      real_inner_comm ((weightMatrixG L α β * projK N d).toEuclideanLin x) s]
    have hsymmGK := isSymmetric_of_isSymm (isSymm_weightMatrixG_mul_projK hL α β)
    rw [hsymmGK]
  have hqLx : quadFormNormSq A₂ (τ • L.toEuclideanLin x) =
      θ * τ ^ 2 * quadFormNormSq (L ^ 2 * weightMatrixG L α β) x +
        τ * quadFormNormSq (L * weightMatrixG L α β) x := by
    rw [quadFormNormSq_def, hA₂_Lx, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, hL.isSymmetric_toEuclideanLin x _, hL.isSymmetric_toEuclideanLin x _,
      ← mul_toEuclideanLin, ← mul_toEuclideanLin, L_mul_G_mul_projK hL, ← mul_assoc L L, ← sq,
      ← quadFormNormSq_def, ← quadFormNormSq_def]
    ring
  have hq2' : quadFormNormSq A₂ (τ • L.toEuclideanLin x + δs) =
      quadFormNormSq A₂ (τ • L.toEuclideanLin x) +
        2 * ⟪A₂.toEuclideanLin (τ • L.toEuclideanLin x), δs⟫ + quadFormNormSq A₂ δs := by
    linarith [hq2]
  rw [← mul_sub, hs'_grp, hq1, hq2', inner_add_right, hs_Lx, hA₂_s, hA₂_Lx, inner_add_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hqLx]
  ring

private lemma term3_eq {N d : ℕ} [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    (ρ τ θ α β : ℝ) (x s δg δs η_K x' s' : EuclideanSpace ℝ (Fin N × Fin d))
    (hKx' : (projK N d).toEuclideanLin x' =
      ((projK N d).toEuclideanLin x - ρ • (L * weightMatrixG L α β).toEuclideanLin x) -
        (weightMatrixG L α β * projK N d).toEuclideanLin (δg + s) + η_K)
    (hs' : s' = s + τ • L.toEuclideanLin x + δs) :
    (1 / 2 : ℝ) * θ * ⟪x', (projK N d).toEuclideanLin s'⟫ -
        (1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin s⟫ =
      (1 / 2 : ℝ) * θ * τ * quadFormNormSq L x -
        (1 / 2 : ℝ) * θ * ρ * τ * quadFormNormSq (L ^ 2 * weightMatrixG L α β) x -
        (1 / 2 : ℝ) * θ * quadFormNormSq (weightMatrixG L α β * projK N d) s -
        (1 / 2 : ℝ) * θ * τ *
          ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ -
        (1 / 2 : ℝ) * θ * ⟪ρ • L.toEuclideanLin x + (projK N d).toEuclideanLin δg,
          (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ -
        (1 / 2 : ℝ) * θ *
          ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, (projK N d).toEuclideanLin δs⟫ +
        (1 / 2 : ℝ) * θ * ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin δs⟫ -
        (1 / 2 : ℝ) * θ * τ *
          ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, L.toEuclideanLin x⟫ -
        (1 / 2 : ℝ) * θ * ⟪ρ • (L * weightMatrixG L α β).toEuclideanLin x +
            (weightMatrixG L α β * projK N d).toEuclideanLin δg,
          (projK N d).toEuclideanLin δs⟫ +
        (1 / 2 : ℝ) * θ * ⟪η_K, (projK N d).toEuclideanLin s + τ • L.toEuclideanLin x +
          (projK N d).toEuclideanLin δs⟫ := by
  have hsymmK := isSymmetric_of_isSymm (projK_isSymm N d)
  have hKL : ∀ z, (projK N d).toEuclideanLin (L.toEuclideanLin z) = L.toEuclideanLin z := fun z ↦ by
    rw [← mul_toEuclideanLin, hL.projK_mul]
  have hxKs : ⟪x', (projK N d).toEuclideanLin s'⟫ =
      ⟪(projK N d).toEuclideanLin x', (projK N d).toEuclideanLin s'⟫ := by
    conv_lhs => rw [← projK_mul_projK N d, mul_toEuclideanLin, ← hsymmK]
  have hKs' : (projK N d).toEuclideanLin s' =
      (projK N d).toEuclideanLin s + τ • L.toEuclideanLin x + (projK N d).toEuclideanLin δs := by
    rw [hs', map_add, map_add, map_smul, hKL]
  set rhs := (projK N d).toEuclideanLin s + τ • L.toEuclideanLin x + (projK N d).toEuclideanLin δs
  have hrow1 : ⟪(projK N d).toEuclideanLin x, rhs⟫ =
      ⟪x, (projK N d).toEuclideanLin s⟫ + τ * quadFormNormSq L x +
        ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin δs⟫ := by
    simp only [rhs, inner_add_right, real_inner_smul_right]
    have h1 : ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin s⟫ =
        ⟪x, (projK N d).toEuclideanLin s⟫ := by
      conv_lhs => rw [hsymmK, ← mul_toEuclideanLin, projK_mul_projK]
    have h2 : ⟪(projK N d).toEuclideanLin x, L.toEuclideanLin x⟫ = quadFormNormSq L x := by
      rw [hsymmK, hKL, quadFormNormSq_def]
    rw [h1, h2]
  have hrow2 : ⟪ρ • (L * weightMatrixG L α β).toEuclideanLin x, rhs⟫ =
      ρ * ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        ρ * τ * quadFormNormSq (L ^ 2 * weightMatrixG L α β) x +
        ⟪ρ • (L * weightMatrixG L α β).toEuclideanLin x, (projK N d).toEuclideanLin δs⟫ := by
    simp only [rhs, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have h1 : ⟪(L * weightMatrixG L α β).toEuclideanLin x, (projK N d).toEuclideanLin s⟫ =
        ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ := by
      rw [← hsymmK, ← mul_toEuclideanLin, ← mul_assoc, hL.projK_mul, inner_LG_eq_inner_L_GKs hL]
    have h2 : ⟪(L * weightMatrixG L α β).toEuclideanLin x, L.toEuclideanLin x⟫ =
        quadFormNormSq (L ^ 2 * weightMatrixG L α β) x := by
      rw [← hL.isSymmetric_toEuclideanLin, ← mul_toEuclideanLin, ← mul_assoc, ← sq,
        real_inner_comm, quadFormNormSq_def]
    rw [h1, h2]; ring
  have hrow3 : ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, rhs⟫ =
      ⟪(projK N d).toEuclideanLin δg, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        τ * ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, L.toEuclideanLin x⟫ +
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, (projK N d).toEuclideanLin δs⟫ := by
    simp only [rhs, inner_add_right, real_inner_smul_right, inner_GK_projK_eq hL]
  have hrow4 : ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, rhs⟫ =
      quadFormNormSq (weightMatrixG L α β * projK N d) s +
        τ * ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, (projK N d).toEuclideanLin δs⟫ := by
    simp only [rhs, inner_add_right, real_inner_smul_right]
    rw [inner_GKs_projK_eq hL,
      real_inner_comm s ((weightMatrixG L α β * projK N d).toEuclideanLin s),
      ← quadFormNormSq_def,
      real_inner_comm (L.toEuclideanLin x) ((weightMatrixG L α β * projK N d).toEuclideanLin s)]
  have hexp : ⟪(projK N d).toEuclideanLin x', rhs⟫ =
      ⟪(projK N d).toEuclideanLin x, rhs⟫ -
        ⟪ρ • (L * weightMatrixG L α β).toEuclideanLin x, rhs⟫ -
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, rhs⟫ -
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, rhs⟫ + ⟪η_K, rhs⟫ := by
    rw [hKx']; simp only [map_add, inner_add_left, inner_sub_left]; ring
  rw [hxKs, hKs']
  change (1 / 2 : ℝ) * θ * ⟪(projK N d).toEuclideanLin x', rhs⟫ -
      (1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin s⟫ = _
  rw [hexp, hrow1, hrow2, hrow3, hrow4]
  simp only [inner_add_left, real_inner_smul_left]
  ring

private lemma term23_quadA2_delta_le {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hτ : 0 < τ) (hτlMin : 1 ≤ τ * lambdaMinPosL L)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (δs : EuclideanSpace ℝ (Fin N × Fin d)) :
    (1 / 2 : ℝ) * quadFormNormSq
        (θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β)) δs ≤
      ‖δs‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hlMin_pos : 0 < lambdaMinPosL L := hL.lambdaMinPosL_pos hN hd
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hKδs : ‖(projK N d).toEuclideanLin δs‖ ^ 2 ≤ ‖δs‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le δs) 2
  have h1 : θ * quadFormNormSq (weightMatrixG L α β * projK N d) δs ≤ ‖δs‖ ^ 2 := by
    have hq := quadFormNormSq_weightMatrixG_mul_projK_le hN hd hL α hβ δs
    rw [hgBar] at hq
    have hqK := hq.trans (mul_le_mul_of_nonneg_left hKδs hgBar_pos.le)
    have hθg : θ * gBar ≤ 1 := by nlinarith
    have hq' := (mul_le_mul_of_nonneg_left hqK hθ_pos.le).trans_eq (mul_assoc _ _ _).symm
    exact hq'.trans ((mul_le_mul_of_nonneg_right hθg (sq_nonneg _)).trans_eq (one_mul _))
  have h2 : τ⁻¹ * quadFormNormSq (pinvQ L * weightMatrixG L α β) δs ≤ ‖δs‖ ^ 2 := by
    have hq := quadFormNormSq_pinvQ_mul_weightMatrixG_le hN hd hL hβ hβα δs
    rw [hgBar] at hq
    have hqK := hq.trans
      (mul_le_mul_of_nonneg_left hKδs (mul_nonneg (inv_nonneg.mpr hlMin_pos.le) hgBar_pos.le))
    have hratio : τ⁻¹ * ((lambdaMinPosL L)⁻¹ * gBar) ≤ 1 := by
      have hdiv : gBar / (τ * lambdaMinPosL L) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      simpa [mul_inv_rev, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hdiv
    have hq' := (mul_le_mul_of_nonneg_left hqK (inv_nonneg.mpr hτ.le)).trans_eq
      (mul_assoc _ _ _).symm
    exact hq'.trans ((mul_le_mul_of_nonneg_right hratio (sq_nonneg _)).trans_eq (one_mul _))
  rw [quadFormNormSq_add_left, quadFormNormSq_smul_left, quadFormNormSq_smul_left]
  linarith

private lemma term23_s_cross_bound {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_θ γ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hτ : 0 < τ)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar)
    (x q δs : EuclideanSpace ℝ (Fin N × Fin d)) :
    let δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x;
    let s := dualGradVarS f x q;
    let lMin := lambdaMinPosL L;
    let lMax := lambdaMaxL L;
    let kG := kappaG L α β;
    let MBar := maxSmoothness M;
    (θ * τ / 2) * ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ -
        (1 / 2 : ℝ) * θ * quadFormNormSq (weightMatrixG L α β * projK N d) s -
        (1 / 2 : ℝ) * θ * ⟪ρ • L.toEuclideanLin x + (projK N d).toEuclideanLin δg,
          (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ +
        τ⁻¹ * ⟪(pinvQ L * weightMatrixG L α β).toEuclideanLin s, δs⟫ +
        (1 / 2 : ℝ) * θ *
          ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, (projK N d).toEuclideanLin δs⟫ ≤
      (-(c_θ / (2 * kG) - (γ + 1 / (τ ^ 2 * lMin ^ 2))) * gBar ^ 2 +
          (1 / 2 : ℝ) * c_θ ^ 2 * gBar ^ 4) * ‖(projK N d).toEuclideanLin s‖ ^ 2 +
        ((1 / (8 * γ)) * c_θ ^ 2 * τ ^ 2 * lMax ^ 2 +
          (1 / (4 * γ)) * c_θ ^ 2 * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)) *
          gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (3 / 8 : ℝ) * ‖δs‖ ^ 2 := by
  dsimp only
  set δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
  set s := dualGradVarS f x q
  set lMin := lambdaMinPosL L; set lMax := lambdaMaxL L
  set kG := kappaG L α β; set MBar := maxSmoothness M
  set kx2 := ‖(projK N d).toEuclideanLin x‖ ^ 2
  set ks2 := ‖(projK N d).toEuclideanLin s‖ ^ 2
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hlMin_pos : 0 < lMin := hL.lambdaMinPosL_pos hN hd
  have hkG_pos : 0 < kG := by linarith [one_le_kappaG hN hd hL hβ hβα]
  have hθ_pos : 0 < θ := by rw [hθ]; positivity
  have hLx_sq := norm_L_sq_le hN hd hL x
  have hGKs_sq := norm_GK_sq_le hN hd hL hβ hβα hgBar s
  have hKδg_sq : ‖(projK N d).toEuclideanLin δg‖ ^ 2 ≤ MBar ^ 2 * kx2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le δg) 2).trans ?_
    dsimp only [kx2]
    rw [norm_sub_rev, ← quadFormNormSq_projK x]
    exact norm_gradAvgAtConsensus_sub_grad_sq_le hf x
  have hKδs_sq : ‖(projK N d).toEuclideanLin δs‖ ^ 2 ≤ ‖δs‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le δs) 2
  have hQGs_sq : ‖(pinvQ L * weightMatrixG L α β).toEuclideanLin s‖ ^ 2 ≤
      lMin⁻¹ ^ 2 * gBar ^ 2 * ks2 := by
    rw [norm_pinvQ_mul_weightMatrixG_sq hL]
    have hq := quadFormNormSq_sq_pinvQ_mul_sq_weightMatrixG_le hN hd hL hβ hβα s
    rwa [hgBar] at hq
  have hb1 : (θ * τ / 2) *
        ⟪L.toEuclideanLin x, (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ ≤
      (1 / (8 * γ)) * c_θ ^ 2 * τ ^ 2 * lMax ^ 2 * gBar ^ 2 * kx2 + (γ / 2) * gBar ^ 2 * ks2 := by
    have hy := mul_inner_le_of_sq hγ (a := θ * τ / 2) (b := 1) hLx_sq hGKs_sq
    rw [mul_one] at hy
    refine hy.trans_eq ?_; rw [hθ]; field_simp [hγ.ne']; ring
  have hb2 : -(1 / 2 : ℝ) * θ * quadFormNormSq (weightMatrixG L α β * projK N d) s ≤
      -(c_θ / (2 * kG)) * gBar ^ 2 * ks2 := by
    have hq := lambdaMinG_mul_norm_projK_sq_le_quadFormNormSq hN hd hL α hβ s
    rw [lambdaMinG_eq_div_kappaG hN hd hL hβ hβα hgBar] at hq
    have hm := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ (1 / 2) * θ)
    have heq : (1 / 2 : ℝ) * θ * ((gBar / kG) * ks2) = (c_θ / (2 * kG)) * gBar ^ 2 * ks2 := by
      rw [hθ]; field_simp [hkG_pos.ne']
    linarith
  have hb3 : -(1 / 2 : ℝ) * θ * ⟪ρ • L.toEuclideanLin x + (projK N d).toEuclideanLin δg,
        (weightMatrixG L α β * projK N d).toEuclideanLin s⟫ ≤
      (1 / (4 * γ)) * c_θ ^ 2 * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2) * gBar ^ 2 * kx2 +
        (γ / 2) * gBar ^ 2 * ks2 := by
    have hnorm : ‖ρ • L.toEuclideanLin x + (projK N d).toEuclideanLin δg‖ ^ 2 ≤
        2 * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2) * kx2 := by
      have hp := norm_add_sq_le_two (ρ • L.toEuclideanLin x) ((projK N d).toEuclideanLin δg)
      have hρL : ‖ρ • L.toEuclideanLin x‖ ^ 2 ≤ ρ ^ 2 * lMax ^ 2 * kx2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact (mul_le_mul_of_nonneg_left hLx_sq (sq_nonneg ρ)).trans_eq (by ring)
      linarith
    have hy := neg_mul_inner_le_of_sq hγ (a := θ / 2) (b := 1) hnorm hGKs_sq
    rw [mul_one, show -((θ / 2) : ℝ) = -(1 / 2 : ℝ) * θ by ring] at hy
    refine hy.trans_eq ?_; rw [hθ]; field_simp [hγ.ne']; ring
  have hb4 : τ⁻¹ * ⟪(pinvQ L * weightMatrixG L α β).toEuclideanLin s, δs⟫ ≤
      (1 / (τ ^ 2 * lMin ^ 2)) * gBar ^ 2 * ks2 + (1 / 4 : ℝ) * ‖δs‖ ^ 2 := by
    have hy := mul_inner_le_of_sq (by positivity : (0 : ℝ) < 1 / 2) (a := τ⁻¹) (b := 1)
      hQGs_sq (le_refl (‖δs‖ ^ 2))
    rw [mul_one] at hy
    refine hy.trans_eq ?_; field_simp [hτ.ne', hlMin_pos.ne']; ring
  have hb5 : (1 / 2 : ℝ) * θ *
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin s, (projK N d).toEuclideanLin δs⟫ ≤
      (1 / 2 : ℝ) * c_θ ^ 2 * gBar ^ 4 * ks2 + (1 / 8 : ℝ) * ‖δs‖ ^ 2 := by
    have hy := mul_inner_le_of_sq (by positivity : (0 : ℝ) < 1 / 4) (a := θ / 2) (b := 1)
      hGKs_sq hKδs_sq
    rw [mul_one, show (θ / 2 : ℝ) = (1 / 2 : ℝ) * θ by ring] at hy
    refine hy.trans_eq ?_; rw [hθ]; ring
  have hsum := add_le_add (add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)) hb5
  exact (le_of_eq (by ring)).trans (hsum.trans_eq (by ring))

private lemma term23_x_delta_bound {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_θ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hτ : 0 < τ)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (x δs : EuclideanSpace ℝ (Fin N × Fin d)) :
    let δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x;
    let lMax := lambdaMaxL L;
    let MBar := maxSmoothness M;
    (1 / 2 : ℝ) * θ * τ * quadFormNormSq L x +
        τ * θ * ⟪(L * weightMatrixG L α β).toEuclideanLin x, δs⟫ +
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin x, δs⟫ +
        (1 / 2 : ℝ) * θ * ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin δs⟫ -
        (1 / 2 : ℝ) * θ * τ *
          ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, L.toEuclideanLin x⟫ -
        (1 / 2 : ℝ) * θ * ⟪ρ • (L * weightMatrixG L α β).toEuclideanLin x +
            (weightMatrixG L α β * projK N d).toEuclideanLin δg,
          (projK N d).toEuclideanLin δs⟫ ≤
      (c_θ * τ * lMax / 2) * gBar * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (((1 / 2 : ℝ) * c_θ + (1 / 2 : ℝ) * c_θ ^ 2) * τ ^ 2 * lMax ^ 2 +
          1 + (1 / 2 : ℝ) * c_θ ^ 2 + (1 / 2 : ℝ) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)) *
          gBar ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (11 / 8 : ℝ) * ‖δs‖ ^ 2 := by
  dsimp only
  set δg := gradient (stackedObjective f) x - gradAvgAtConsensus f x
  set lMax := lambdaMaxL L; set MBar := maxSmoothness M
  set kx2 := ‖(projK N d).toEuclideanLin x‖ ^ 2
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hθ_pos : 0 < θ := by rw [hθ]; positivity
  have hLx_sq := norm_L_sq_le hN hd hL x
  have hLGx_sq : ‖(L * weightMatrixG L α β).toEuclideanLin x‖ ^ 2 ≤
      lMax ^ 2 * gBar ^ 2 * kx2 := by
    rw [norm_mul_weightMatrixG_sq hL]; exact quadFormNormSq_L2G2_le hN hd hL hβ hβα hgBar x
  have hGKx_sq := norm_GK_sq_le hN hd hL hβ hβα hgBar x
  have hGKδg_sq := norm_GK_gradDiff_sq_le hN hd hL hf hβ hβα hgBar x
  have hKδs_sq : ‖(projK N d).toEuclideanLin δs‖ ^ 2 ≤ ‖δs‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le δs) 2
  have hb1 : (1 / 2 : ℝ) * θ * τ * quadFormNormSq L x ≤ (c_θ * τ * lMax / 2) * gBar * kx2 := by
    have hq := hL.quadFormNormSq_le_lambdaMaxL_mul_norm_projK_sq hN hd x
    refine (mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 1 / 2 * θ * τ)).trans_eq ?_
    rw [hθ]; ring
  have hb2 : τ * θ * ⟪(L * weightMatrixG L α β).toEuclideanLin x, δs⟫ ≤
      (1 / 2 : ℝ) * c_θ * τ ^ 2 * lMax ^ 2 * gBar ^ 2 * kx2 + (1 / 2 : ℝ) * ‖δs‖ ^ 2 := by
    have hy := mul_inner_le_of_sq one_pos (a := τ * θ) (b := 1) hLGx_sq (le_refl (‖δs‖ ^ 2))
    rw [mul_one] at hy
    have hθg : θ ^ 2 * gBar ^ 2 ≤ c_θ * gBar ^ 2 := by
      have h1 : θ ^ 2 ≤ θ := by rw [sq]; exact mul_le_of_le_one_right hθ_pos.le hθ_le
      calc θ ^ 2 * gBar ^ 2 ≤ θ * gBar ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg gBar)
        _ = (c_θ * gBar ^ 2) * gBar := by rw [hθ]; ring
        _ ≤ c_θ * gBar ^ 2 := mul_le_of_le_one_right (by positivity) hgBar_le
    have hle : ((τ * θ) ^ 2 / (2 * 1)) * (lMax ^ 2 * gBar ^ 2 * kx2) ≤
        (1 / 2 : ℝ) * c_θ * τ ^ 2 * lMax ^ 2 * gBar ^ 2 * kx2 := by
      have hm := mul_le_mul_of_nonneg_left hθg
        (by positivity : (0 : ℝ) ≤ (1 / 2) * τ ^ 2 * lMax ^ 2 * kx2)
      refine hm.trans_eq' ?_ |>.trans_eq ?_ <;> ring
    linarith [hy, hle]
  have hb3 : ⟪(weightMatrixG L α β * projK N d).toEuclideanLin x, δs⟫ ≤
      gBar ^ 2 * kx2 + (1 / 4 : ℝ) * ‖δs‖ ^ 2 := by
    have hy := mul_inner_le_of_sq (by positivity : (0 : ℝ) < 1 / 2) (a := 1) (b := 1)
      hGKx_sq (le_refl (‖δs‖ ^ 2))
    rw [one_mul, one_mul] at hy
    refine hy.trans_eq ?_; dsimp only [kx2]; ring
  have hb4 : (1 / 2 : ℝ) * θ * ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin δs⟫ ≤
      (1 / 2 : ℝ) * c_θ ^ 2 * gBar ^ 2 * kx2 + (1 / 8 : ℝ) * ‖δs‖ ^ 2 := by
    have hy := mul_inner_le_of_sq (by positivity : (0 : ℝ) < 1 / 4) (a := θ / 2) (b := 1)
      (le_refl kx2) hKδs_sq
    rw [mul_one, show (θ / 2 : ℝ) = (1 / 2 : ℝ) * θ by ring] at hy
    refine hy.trans_eq ?_; rw [hθ]; ring
  have hb5 : -(1 / 2 : ℝ) * θ * τ *
        ⟪(weightMatrixG L α β * projK N d).toEuclideanLin δg, L.toEuclideanLin x⟫ ≤
      (1 / 8 : ℝ) * MBar ^ 2 * gBar ^ 2 * kx2 +
        (1 / 2 : ℝ) * c_θ ^ 2 * τ ^ 2 * lMax ^ 2 * gBar ^ 2 * kx2 := by
    have hy := neg_mul_inner_le_of_sq one_pos (a := 1 / 2) (b := θ * τ) hGKδg_sq hLx_sq
    rw [show -((1 / 2 : ℝ) * (θ * τ)) = -(1 / 2 : ℝ) * θ * τ by ring] at hy
    refine hy.trans_eq ?_; rw [hθ]; ring
  have hb6 : -(1 / 2 : ℝ) * θ * ⟪ρ • (L * weightMatrixG L α β).toEuclideanLin x +
        (weightMatrixG L α β * projK N d).toEuclideanLin δg, (projK N d).toEuclideanLin δs⟫ ≤
      (1 / 4 : ℝ) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2) * gBar ^ 2 * kx2 + (1 / 2 : ℝ) * ‖δs‖ ^ 2 := by
    have hnorm : ‖ρ • (L * weightMatrixG L α β).toEuclideanLin x +
          (weightMatrixG L α β * projK N d).toEuclideanLin δg‖ ^ 2 ≤
        2 * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2) * gBar ^ 2 * kx2 := by
      have hp := norm_add_sq_le_two (ρ • (L * weightMatrixG L α β).toEuclideanLin x)
        ((weightMatrixG L α β * projK N d).toEuclideanLin δg)
      have hρLG : ‖ρ • (L * weightMatrixG L α β).toEuclideanLin x‖ ^ 2 ≤
          ρ ^ 2 * lMax ^ 2 * gBar ^ 2 * kx2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact (mul_le_mul_of_nonneg_left hLGx_sq (sq_nonneg ρ)).trans_eq (by ring)
      linarith
    have hy := neg_mul_inner_le_of_sq one_pos (a := 1 / 2) (b := θ) hnorm hKδs_sq
    rw [show -((1 / 2 : ℝ) * θ) = -(1 / 2 : ℝ) * θ by ring] at hy
    have hθsq : θ ^ 2 ≤ 1 := pow_le_one₀ hθ_pos.le hθ_le
    have hθ2 : (1 * θ ^ 2 / 2) * ‖δs‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖δs‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [hy, hθ2]
  have hM_slack : 0 ≤ (1 / 4 : ℝ) * ρ ^ 2 * lMax ^ 2 * gBar ^ 2 * kx2 +
      (1 / 8 : ℝ) * MBar ^ 2 * gBar ^ 2 * kx2 := by positivity
  have hsum := add_le_add (add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4))
    (add_le_add (add_le_add hb5 hb6) hM_slack)
  exact (le_of_eq (by ring)).trans (hsum.trans_eq (by ring))

private lemma term23_eta_bound {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {c_θ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar)
    (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (x s δs η_K : EuclideanSpace ℝ (Fin N × Fin d)) :
    (1 / 2 : ℝ) * θ * ⟪η_K, (projK N d).toEuclideanLin s + τ • L.toEuclideanLin x +
        (projK N d).toEuclideanLin δs⟫ ≤
      (1 / (4 * gBar)) * ‖η_K‖ ^ 2 +
        (3 / 4 : ℝ) * c_θ ^ 2 * gBar ^ 3 * ‖(projK N d).toEuclideanLin s‖ ^ 2 +
        (3 / 4 : ℝ) * c_θ * τ ^ 2 * (lambdaMaxL L) ^ 2 * gBar ^ 2 *
          ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (3 / 4 : ℝ) * ‖δs‖ ^ 2 := by
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hθ_pos : 0 < θ := by rw [hθ]; positivity
  have hLx_sq := norm_L_sq_le hN hd hL x
  have hτLx : ‖τ • L.toEuclideanLin x‖ ^ 2 ≤
      τ ^ 2 * (lambdaMaxL L) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left hLx_sq (sq_nonneg τ)).trans_eq (by ring)
  have hKδs_sq : ‖(projK N d).toEuclideanLin δs‖ ^ 2 ≤ ‖δs‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le δs) 2
  have hsplit : (1 / 2 : ℝ) * θ *
        ⟪η_K, (projK N d).toEuclideanLin s + τ • L.toEuclideanLin x +
          (projK N d).toEuclideanLin δs⟫ =
      (1 * (θ / 2)) * ⟪η_K, (projK N d).toEuclideanLin s⟫ +
        (1 * (θ / 2)) * ⟪η_K, τ • L.toEuclideanLin x⟫ +
        (1 * (θ / 2)) * ⟪η_K, (projK N d).toEuclideanLin δs⟫ := by
    simp only [inner_add_right]; ring
  have hy1 := mul_inner_le_of_sq (by positivity : 0 < 6 * gBar) (a := 1) (b := θ / 2)
    (le_refl (‖η_K‖ ^ 2)) (le_refl (‖(projK N d).toEuclideanLin s‖ ^ 2))
  have hy2 := mul_inner_le_of_sq (by positivity : 0 < 6 * gBar) (a := 1) (b := θ / 2)
    (le_refl (‖η_K‖ ^ 2)) hτLx
  have hy3 := mul_inner_le_of_sq (by positivity : 0 < 6 * gBar) (a := 1) (b := θ / 2)
    (le_refl (‖η_K‖ ^ 2)) hKδs_sq
  have hcoe1 : (1 : ℝ) ^ 2 / (2 * (6 * gBar)) = 1 / (12 * gBar) := by ring
  have hcoe2 : (6 * gBar) * (θ / 2) ^ 2 / 2 = (3 / 4 : ℝ) * θ ^ 2 * gBar := by ring
  rw [hcoe1, hcoe2] at hy1 hy2 hy3
  have hb1 : (3 / 4 : ℝ) * θ ^ 2 * gBar * ‖(projK N d).toEuclideanLin s‖ ^ 2 =
      (3 / 4 : ℝ) * c_θ ^ 2 * gBar ^ 3 * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by rw [hθ]; ring
  have hb2 : (3 / 4 : ℝ) * θ ^ 2 * gBar *
        (τ ^ 2 * (lambdaMaxL L) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2) ≤
      (3 / 4 : ℝ) * c_θ * τ ^ 2 * (lambdaMaxL L) ^ 2 * gBar ^ 2 *
        ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
    have h1 : θ ^ 2 ≤ θ := by rw [sq]; exact mul_le_of_le_one_right hθ_pos.le hθ_le
    have hθg : θ ^ 2 * gBar ≤ c_θ * gBar ^ 2 :=
      (mul_le_mul_of_nonneg_right h1 hgBar_pos.le).trans_eq (by rw [hθ]; ring)
    have hm := mul_le_mul_of_nonneg_left hθg
      (by positivity : 0 ≤ (3 / 4 : ℝ) * τ ^ 2 * (lambdaMaxL L) ^ 2 *
        ‖(projK N d).toEuclideanLin x‖ ^ 2)
    refine hm.trans_eq' ?_ |>.trans_eq ?_ <;> ring
  have hb3 : (3 / 4 : ℝ) * θ ^ 2 * gBar * ‖δs‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖δs‖ ^ 2 := by
    have hθ2g : θ ^ 2 * gBar ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hθ_pos.le hθ_le) hgBar_le hgBar_pos.le zero_le_one).trans_eq
        (one_mul 1)
    have hm := mul_le_mul_of_nonneg_right hθ2g (by positivity : (0 : ℝ) ≤ (3 / 4) * ‖δs‖ ^ 2)
    refine hm.trans_eq' ?_ |>.trans_eq ?_ <;> ring
  have h1 := add_le_add (add_le_add hy1 hy2) hy3
  have h2 := add_le_add (add_le_add (le_of_eq hb1) hb2) hb3
  have hη : 3 * ((1 / (12 * gBar)) * ‖η_K‖ ^ 2) = (1 / (4 * gBar)) * ‖η_K‖ ^ 2 := by ring
  rw [hsplit]; linarith

private lemma term23_arith
    {t2 t3 xGKs qLG qL2G sx xr eta qA ks2 kx2 ds2 η2 c_θ γ lMin lMax kG MBar ρ τ gBar θ : ℝ}
    (hθ_pos : 0 ≤ θ) (hτ_pos : 0 ≤ τ) (hτρ : τ ≤ ρ) (hqL2G_nn : 0 ≤ qL2G)
    (hγ_pos : 0 < γ) (hkx2 : 0 ≤ kx2)
    (h_s : sx ≤
      (-(c_θ / (2 * kG) - (γ + 1 / (τ ^ 2 * lMin ^ 2))) * gBar ^ 2 +
          (1 / 2 : ℝ) * c_θ ^ 2 * gBar ^ 4) * ks2 +
        ((1 / (8 * γ)) * c_θ ^ 2 * τ ^ 2 * lMax ^ 2 +
          (1 / (4 * γ)) * c_θ ^ 2 * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)) * gBar ^ 2 * kx2 +
        (3 / 8 : ℝ) * ds2)
    (h_x : xr ≤
      (c_θ * τ * lMax / 2) * gBar * kx2 +
        (((1 / 2 : ℝ) * c_θ + (1 / 2 : ℝ) * c_θ ^ 2) * τ ^ 2 * lMax ^ 2 +
          1 + (1 / 2 : ℝ) * c_θ ^ 2 + (1 / 2 : ℝ) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)) *
          gBar ^ 2 * kx2 +
        (11 / 8 : ℝ) * ds2)
    (h_eta : eta ≤
      (1 / (4 * gBar)) * η2 + (3 / 4 : ℝ) * c_θ ^ 2 * gBar ^ 3 * ks2 +
        (3 / 4 : ℝ) * c_θ * τ ^ 2 * lMax ^ 2 * gBar ^ 2 * kx2 + (3 / 4 : ℝ) * ds2)
    (h_qA : qA ≤ ds2)
    (h_eq : t2 + t3 = xGKs + (1 / 2 : ℝ) * θ * τ * (τ - ρ) * qL2G +
      (1 / 2 : ℝ) * τ * qLG + sx + xr + eta + qA) :
    t2 + t3 ≤
      xGKs + (1 / 2 : ℝ) * τ * qLG +
        (c_θ * τ * lMax / 2) * gBar * kx2 +
        (((1 / 2 : ℝ) * c_θ + (1 / (8 * γ)) * c_θ ^ 2 + (1 / 2 : ℝ) * c_θ ^ 2 +
            (3 / 4 : ℝ) * c_θ) * τ ^ 2 * lMax ^ 2 +
          1 + (1 / 2 : ℝ) * c_θ ^ 2 +
          (1 / (4 * γ) + 1 / 2) * (1 + c_θ ^ 2) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)) *
          gBar ^ 2 * kx2 +
        (-(c_θ / (2 * kG) - (γ + 1 / (τ ^ 2 * lMin ^ 2))) * gBar ^ 2 +
          (3 / 4 : ℝ) * c_θ ^ 2 * gBar ^ 3 + (1 / 2 : ℝ) * c_θ ^ 2 * gBar ^ 4) * ks2 +
        (7 / 2 : ℝ) * ds2 + (1 / (4 * gBar)) * η2 := by
  have hL2G_np : (1 / 2 : ℝ) * θ * τ * (τ - ρ) * qL2G ≤ 0 := by
    have h1 : 0 ≤ (1 / 2 : ℝ) * θ * τ * qL2G := by positivity
    nlinarith
  have hslack : 0 ≤ ((1 / (4 * γ)) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2) +
      (1 / 2 : ℝ) * c_θ ^ 2 * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)) * gBar ^ 2 * kx2 := by positivity
  have hsum := add_le_add (add_le_add (add_le_add hL2G_np h_s) (add_le_add h_x h_eta))
    (add_le_add h_qA hslack)
  rw [h_eq]
  exact (le_of_eq (by ring)).trans ((add_le_add_left hsum (xGKs + (1 / 2 : ℝ) * τ * qLG)).trans_eq
    (by ring))

private lemma term2_term3_bound_vec {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_θ γ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hτ : 0 < τ)
    (hτlMin : 1 ≤ τ * lambdaMinPosL L) (hτρ : τ ≤ ρ)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (x_k q_k x_next q_next η_K δs : EuclideanSpace ℝ (Fin N × Fin d))
    (hKx' : (projK N d).toEuclideanLin x_next =
      ((projK N d).toEuclideanLin x_k - ρ • (L * weightMatrixG L α β).toEuclideanLin x_k) -
        (weightMatrixG L α β * projK N d).toEuclideanLin
          ((gradient (stackedObjective f) x_k - gradAvgAtConsensus f x_k) +
            dualGradVarS f x_k q_k) + η_K)
    (hs' : dualGradVarS f x_next q_next =
      dualGradVarS f x_k q_k + τ • L.toEuclideanLin x_k + δs) :
    let A₂ := θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β);
    let s_k := dualGradVarS f x_k q_k;
    let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L;
    let kG := kappaG L α β; let MBar := maxSmoothness M;
    (1 / 2 : ℝ) * quadFormNormSq A₂ (dualGradVarS f x_next q_next) -
        (1 / 2 : ℝ) * quadFormNormSq A₂ s_k +
        ((1 / 2 : ℝ) * θ * ⟪x_next, (projK N d).toEuclideanLin (dualGradVarS f x_next q_next)⟫ -
          (1 / 2 : ℝ) * θ * ⟪x_k, (projK N d).toEuclideanLin s_k⟫) ≤
      ⟪x_k, (weightMatrixG L α β * projK N d).toEuclideanLin s_k⟫ +
        (1 / 2 : ℝ) * τ * quadFormNormSq (L * weightMatrixG L α β) x_k +
        (c_θ * τ * lMax / 2) * gBar * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 +
        (((1 / 2 : ℝ) * c_θ + (1 / (8 * γ)) * c_θ ^ 2 + (1 / 2 : ℝ) * c_θ ^ 2 +
            (3 / 4 : ℝ) * c_θ) * τ ^ 2 * lMax ^ 2 +
          1 + (1 / 2 : ℝ) * c_θ ^ 2 +
          (1 / (4 * γ) + 1 / 2) * (1 + c_θ ^ 2) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)) *
          gBar ^ 2 * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 +
        (-(c_θ / (2 * kG) - (γ + 1 / (τ ^ 2 * lMin ^ 2))) * gBar ^ 2 +
          (3 / 4 : ℝ) * c_θ ^ 2 * gBar ^ 3 + (1 / 2 : ℝ) * c_θ ^ 2 * gBar ^ 4) *
          ‖(projK N d).toEuclideanLin s_k‖ ^ 2 +
        (7 / 2 : ℝ) * ‖δs‖ ^ 2 + (1 / (4 * gBar)) * ‖η_K‖ ^ 2 := by
  dsimp only
  set s_k := dualGradVarS f x_k q_k
  set δg := gradient (stackedObjective f) x_k - gradAvgAtConsensus f x_k
  have hθ_pos : 0 < θ := by
    have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
    rw [hθ]; positivity
  have ht2 := term2_eq hL (θ := θ) (α := α) (β := β) hτ x_k s_k δs
    (dualGradVarS f x_next q_next) hs'
  rw [← inner_GKs_projK_eq hL α β s_k δs] at ht2
  have ht3 := term3_eq hL ρ τ θ α β x_k s_k δg δs η_K x_next (dualGradVarS f x_next q_next) hKx' hs'
  exact term23_arith hθ_pos.le hτ.le hτρ (quadFormNormSq_L2G_nonneg hN hd hL hβ hβα x_k) hγ
    (sq_nonneg _)
    (term23_s_cross_bound hN hd hL hf hβ hβα hgBar hγ hτ hc_θ hθ x_k q_k δs)
    (term23_x_delta_bound hN hd hL hf hβ hβα hgBar hτ hc_θ hθ hθ_le hgBar_le x_k δs)
    (term23_eta_bound hN hd hL hβ hβα hgBar hc_θ hθ hθ_le hgBar_le x_k s_k δs η_K)
    (term23_quadA2_delta_le hN hd hL hβ hβα hgBar hτ hτlMin hθ_pos hθ_le hgBar_le δs)
    (by rw [ht2, ht3]; ring)

end Helpers

/-! ### 2. Positivity of Stationarity-Rate Coefficient $\zeta_5$ -/

/-- Strict positivity $\zeta_5 > 0$ when $\bar{g} > 0$, $\alpha > 0$,
$\xi_2 \bar{g} < \xi_1$, and $\xi_7 \alpha < \xi_6$. -/
theorem lyapZeta5_pos {xi1 xi2 xi6 xi7 gBar α : ℝ} (hgBar : 0 < gBar) (hα : 0 < α)
    (h12 : xi2 * gBar < xi1) (h67 : xi7 * α < xi6) :
    0 < lyapZeta5 xi1 xi2 xi6 xi7 gBar α := by
  rw [lyapZeta5_apply, lt_min_iff]
  exact ⟨mul_pos hgBar (sub_pos.mpr h12), mul_pos hα (sub_pos.mpr h67)⟩

/-! ### 3. Repaired One-Step Lyapunov Descent -/

section OneStepDescent

/-- **Repaired Lemma 1 (Eq. (29), `single-column_SupplementaryMaterial.tex:442-454`, reduced
$\mathrm{DPP}^2$ trajectory)**: one-step primal-dual Lyapunov descent inequality for decoupled dual
stepsize $0 < \tau \le \rho$ and $\theta = \bar{c}_\theta \bar{g} \le 1$. -/
theorem lyapunovV_dpp2ReducedState_succ_sub_le {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_α c_θ γ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hτ : 0 < τ)
    (hτlMin : 1 ≤ τ * lambdaMinPosL L) (hτρ : τ ≤ ρ) (hα_pos : 0 < α) (hα : α = c_α * gBar)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1) (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
    let q_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).2
    let x_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1
    let q_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).2
    let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L
    let kG := kappaG L α β; let MBar := maxSmoothness M
    lyapunovV f L τ θ α β x_next q_next - lyapunovV f L τ θ α β x_k q_k ≤
      -(gBar * (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ - lyapXi2 lMax MBar c_θ γ τ ρ * gBar)) *
          ‖(projK N d).toEuclideanLin x_k‖ ^ 2 -
        (gBar ^ 2 * (lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2)) *
          ‖(projK N d).toEuclideanLin (dualGradVarS f x_k q_k)‖ ^ 2 -
        (α * (lyapXi6 - lyapXi7 MBar * α)) *
          ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)‖ ^ 2 -
        (α / 8) * ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f x_k)‖ ^ 2 +
        noiseWeightD1 lMax MBar τ gBar α * ‖w k‖ ^ 2 + noiseWeightD2 lMax gBar β * ‖e k‖ ^ 2 := by
  dsimp only
  set x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
  set q_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).2
  set x_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1
  set q_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).2
  set η_K := ((projK N d).toEuclideanLin (w k) -
    ρ • (L * weightMatrixG L α β).toEuclideanLin (w k)) + β • L.toEuclideanLin (e k)
  set δs := τ • L.toEuclideanLin (w k) + (gradAvgAtConsensus f x_next - gradAvgAtConsensus f x_k)
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hρ_pos : 0 < ρ := hτ.trans_le hτρ
  have ht1 := term1_bound_vec hN hd hL hf hβ hβα hgBar hγ hρ_pos.le hgBar_le hρgBar x_k q_k η_K
    x_next (projK_dpp2ReducedState_succ_fst hL f ρ τ α β w e x₀ k)
  have ht23 := term2_term3_bound_vec hN hd hL hf hβ hβα hgBar hγ hτ hτlMin hτρ hc_θ hθ hθ_le
    hgBar_le x_k q_k x_next q_next η_K δs (projK_dpp2ReducedState_succ_fst hL f ρ τ α β w e x₀ k)
    (dualGradVarS_dpp2ReducedState_succ L f ρ τ α β w e x₀ k)
  have ht4 := term4_bound (ρ := ρ) (τ := τ) (β := β) hL hf hα_pos hα w e x₀ k
  have hLG_lb : lambdaMinPosL L * (gBar / kappaG L α β) * ‖(projK N d).toEuclideanLin x_k‖ ^ 2 ≤
      quadFormNormSq (L * weightMatrixG L α β) x_k := by
    have h := lambdaMinPosL_mul_lambdaMinG_le_quadFormNormSq hN hd hL hβ hβα x_k
    rwa [lambdaMinG_eq_div_kappaG hN hd hL hβ hβα hgBar] at h
  have hLG_c : -(ρ - τ / 2) * quadFormNormSq (L * weightMatrixG L α β) x_k ≤
      -(ρ - τ / 2) * (lambdaMinPosL L / kappaG L α β) * gBar *
        ‖(projK N d).toEuclideanLin x_k‖ ^ 2 := by
    have h1 := neg_le_neg (mul_le_mul_of_nonneg_left hLG_lb (by linarith : 0 ≤ ρ - τ / 2))
    exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
  have hη := mul_le_mul_of_nonneg_left
    (norm_noise_etaK_sq_le hN hd hL hβ hβα hρ_pos.le (hgBar ▸ hρgBar) (w k) (e k))
    (by positivity : 0 ≤ 1 / 2 + 3 / (4 * gBar))
  have hδs := mul_le_mul_of_nonneg_left
    (norm_deltaS_sq_le hN hd hL hf ρ τ α β w e x₀ k) (by positivity : (0 : ℝ) ≤ 7 / 2)
  have hslack : 0 ≤ (1 * τ ^ 2 * (lambdaMaxL L) ^ 2) * gBar ^ 2 *
      ‖(projK N d).toEuclideanLin x_k‖ ^ 2 +
      c_θ ^ 2 * gBar ^ 4 * ‖(projK N d).toEuclideanLin (dualGradVarS f x_k q_k)‖ ^ 2 := by
    positivity
  have hsum := add_le_add (add_le_add (add_le_add ht1 ht23) (add_le_add ht4 hLG_c))
    (add_le_add (add_le_add hη hδs) hslack)
  rw [← add_le_add_iff_right (-(ρ - τ / 2) * quadFormNormSq (L * weightMatrixG L α β) x_k +
    (1 / 2 + 3 / (4 * gBar)) * ‖η_K‖ ^ 2 + (7 / 2 : ℝ) * ‖δs‖ ^ 2)]
  refine (le_of_eq ?_).trans (hsum.trans_eq ?_)
  · rw [lyapunovV_apply, lyapunovV_apply]; ring
  · simp only [lyapXi1_apply, lyapXi2_apply, lyapXi3_apply, lyapXi4_apply, lyapXi5_apply,
      lyapXi6_def, lyapXi7_apply, noiseWeightD1_apply, noiseWeightD2_apply]
    field_simp [hgBar_pos.ne', hα_pos.ne']; ring

/-- **Repaired Lemma 1 (Eq. (29), `single-column_SupplementaryMaterial.tex:442-454`, generalized
$\mathrm{DPP}^2$ trajectory)**: one-step Lyapunov descent inequality along `dpp2GenState` for every
mixing sequence $\eta : \mathbb{N} \to \mathbb{R}$, via `dpp2GenState_proj_eq_dpp2ReducedState`. -/
theorem lyapunovV_dpp2GenState_succ_sub_le {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_α c_θ γ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hτ : 0 < τ)
    (hτlMin : 1 ≤ τ * lambdaMinPosL L) (hτρ : τ ≤ ρ) (hα_pos : 0 < α) (hα : α = c_α * gBar)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let x_k := (dpp2GenState f L ρ τ α β η w e x₀ k).1
    let q_k := (dpp2GenState f L ρ τ α β η w e x₀ k).2.2
    let x_next := (dpp2GenState f L ρ τ α β η w e x₀ (k + 1)).1
    let q_next := (dpp2GenState f L ρ τ α β η w e x₀ (k + 1)).2.2
    let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L
    let kG := kappaG L α β; let MBar := maxSmoothness M
    lyapunovV f L τ θ α β x_next q_next - lyapunovV f L τ θ α β x_k q_k ≤
      -(gBar * (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ - lyapXi2 lMax MBar c_θ γ τ ρ * gBar)) *
          ‖(projK N d).toEuclideanLin x_k‖ ^ 2 -
        (gBar ^ 2 * (lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2)) *
          ‖(projK N d).toEuclideanLin (dualGradVarS f x_k q_k)‖ ^ 2 -
        (α * (lyapXi6 - lyapXi7 MBar * α)) *
          ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)‖ ^ 2 -
        (α / 8) * ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f x_k)‖ ^ 2 +
        noiseWeightD1 lMax MBar τ gBar α * ‖w k‖ ^ 2 + noiseWeightD2 lMax gBar β * ‖e k‖ ^ 2 := by
  have hρ_ne : ρ ≠ 0 := (hτ.trans_le hτρ).ne'
  have hp0 := dpp2GenState_proj_eq_dpp2ReducedState f L hρ_ne τ α β η w e x₀ k
  have hp1 := dpp2GenState_proj_eq_dpp2ReducedState f L hρ_ne τ α β η w e x₀ (k + 1)
  dsimp only
  rw [congrArg Prod.fst hp0, congrArg Prod.snd hp0, congrArg Prod.fst hp1, congrArg Prod.snd hp1]
  exact lyapunovV_dpp2ReducedState_succ_sub_le hN hd hL hf hβ hβα hgBar hγ hτ hτlMin hτρ hα_pos
    hα hc_θ hθ hθ_le hgBar_le hρgBar w e x₀ k

/-- **Noiseless repaired Lemma 1** along `dpp2GenState` for $\mathbf{w} = 0$, $\mathbf{e} = 0$. -/
theorem lyapunovV_dpp2GenState_noiseless_succ_le {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_α c_θ γ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hτ : 0 < τ)
    (hτlMin : 1 ≤ τ * lambdaMinPosL L) (hτρ : τ ≤ ρ) (hα_pos : 0 < α) (hα : α = c_α * gBar)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let x_k := (dpp2GenState f L ρ τ α β η 0 0 x₀ k).1
    let q_k := (dpp2GenState f L ρ τ α β η 0 0 x₀ k).2.2
    let x_next := (dpp2GenState f L ρ τ α β η 0 0 x₀ (k + 1)).1
    let q_next := (dpp2GenState f L ρ τ α β η 0 0 x₀ (k + 1)).2.2
    lyapunovV f L τ θ α β x_next q_next - lyapunovV f L τ θ α β x_k q_k ≤
      -(gBar * (lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M) c_α c_θ
            τ ρ - lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ * gBar)) *
          ‖(projK N d).toEuclideanLin x_k‖ ^ 2 -
        (gBar ^ 2 * (lyapXi3 (lambdaMinPosL L) (kappaG L α β) c_θ γ τ -
            lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2)) *
          ‖(projK N d).toEuclideanLin (dualGradVarS f x_k q_k)‖ ^ 2 -
        (α * (lyapXi6 - lyapXi7 (maxSmoothness M) * α)) *
          ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)‖ ^ 2 -
        (α / 8) * ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f x_k)‖ ^ 2 := by
  have h := lyapunovV_dpp2GenState_succ_sub_le hN hd hL hf hβ hβα hgBar hγ hτ hτlMin hτρ hα_pos hα
    hc_θ hθ hθ_le hgBar_le hρgBar η 0 0 x₀ k
  simpa using h

end OneStepDescent

end Papers.arxiv_2511_02283

end
