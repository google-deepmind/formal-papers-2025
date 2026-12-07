module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.Defs

/-!
# Augmented Lagrangian Subproblem and Primal Weight Matrix Spectral API

Augmented Lagrangian and linearized proximal primal-dual subproblem
(Eqs. (5)–(9), `single-column_SupplementaryMaterial.tex:268-288`) and spectral theory of the
distributed stepsize matrix $\mathbf{G} = \alpha \mathbf{I}_{N d} - \beta \mathbf{L}$ from
Ou, Wang, Liu, and Lu (`arXiv:2511.02283v1`), formalized under standard Lean axioms.

## Main declarations

- **Augmented Lagrangian and proximal subproblem**: `augLagrangian`, `proxAugLagObj`,
  `dualAscentStep`, `augLagrangian_of_mem_consensusSubspace`,
  `proxAugLagObj_sub_eq_half_quadFormNormSq`, `isMinOn_univ_proxAugLagObj_iff_foc`,
  `isMinOn_univ_proxAugLagObj_iff_eq`, `existsUnique_isMinOn_univ_proxAugLagObj`.
- **Weight matrix $\mathbf{G}$ and spectral API**: `weightMatrixG`, `lambdaMaxG`, `lambdaMinG`,
  `kappaG`, `projJ_mul_weightMatrixG`, `weightMatrixG_mul_projJ`,
  `projK_mul_weightMatrixG_comm`, `pinvQ_mul_weightMatrixG_comm`, `posDef_weightMatrixG`,
  Rayleigh and operator-norm bounds (`norm_weightMatrixG_mul_projK_le`,
  `norm_inv_weightMatrixG_mul_projK_le`, and quadratic-form bounds for $\mathbf{G}\mathbf{K}$,
  $\mathbf{G}^2\mathbf{K}$, $\mathbf{G}^{-1}\mathbf{K}$, $\mathbf{G}^{-2}\mathbf{K}$,
  $\mathbf{L}\mathbf{G}$, $\mathbf{L}^2\mathbf{G}$, $\mathbf{L}\mathbf{G}^2$,
  $\mathbf{L}^2\mathbf{G}^2$, $\mathbf{Q}\mathbf{G}$, $\mathbf{Q}^2\mathbf{G}^2$), and
  $(\bar{c}_\alpha, \bar{g})$ parameterization identities (`lambdaMaxG_param`,
  `lambdaMinG_param`, `kappaG_param`, `posDef_weightMatrixG_param`).

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section III, Eqs. (5)–(9) (`single-column_SupplementaryMaterial.tex:268-288`):
  `augLagrangian`, `proxAugLagObj`, `dualAscentStep`, `isMinOn_univ_proxAugLagObj_iff_foc`,
  `isMinOn_univ_proxAugLagObj_iff_eq`, `existsUnique_isMinOn_univ_proxAugLagObj`.
- Section III-A Eq. (15) (`single-column_SupplementaryMaterial.tex:311`), Section IV Eqs. (22)
  and (27) (`single-column_SupplementaryMaterial.tex:407-414, 435`), and Appendix A Eq. (41)
  (`single-column_SupplementaryMaterial.tex:682`): `weightMatrixG`,
  `lambdaMaxG`, `lambdaMinG`, `kappaG`, `posDef_weightMatrixG`, `projJ_mul_weightMatrixG`,
  `lambdaMinG_param`, `kappaG_param`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace Set
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Augmented Lagrangian and Proximal Primal-Dual Subproblem -/

section ProxPrimalDual

variable {N d : ℕ}

private lemma isHermitian_iff_isSymm_mat {ι : Type*} {A : Matrix ι ι ℝ} :
    A.IsHermitian ↔ A.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma posDef_mul_inv {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma posDef_inv_mul {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

section AugLagDefs

variable (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
  (L B : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ : ℝ)

/-- Augmented Lagrangian $\mathrm{AL}(\mathbf{x}, \mathbf{v}) = \tilde{f}(\mathbf{x}) +
\langle \mathbf{v}, \mathbf{L}^{1/2}\mathbf{x} \rangle +
\frac{\rho}{2} \|\mathbf{x}\|_{\mathbf{L}}^2$. -/
def augLagrangian (x v : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  stackedObjective f x + ⟪v, (CFC.sqrt L).toEuclideanLin x⟫ + ρ / 2 * quadFormNormSq L x
theorem augLagrangian_def : augLagrangian f L ρ = fun x v ↦
    stackedObjective f x + ⟪v, (CFC.sqrt L).toEuclideanLin x⟫ + ρ / 2 * quadFormNormSq L x := by rfl
@[simp, grind =] theorem augLagrangian_apply (x v : EuclideanSpace ℝ (Fin N × Fin d)) :
    augLagrangian f L ρ x v =
      stackedObjective f x + ⟪v, (CFC.sqrt L).toEuclideanLin x⟫ + ρ / 2 * quadFormNormSq L x := by
  rfl

/-- Linearized proximal augmented Lagrangian subproblem objective around $(\mathbf{x}_k,
\mathbf{v}_k)$. -/
def proxAugLagObj (x_k v_k x : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  stackedObjective f x_k + ⟪gradient (stackedObjective f) x_k, x - x_k⟫ +
    ⟪v_k, (CFC.sqrt L).toEuclideanLin x⟫ + ρ / 2 * quadFormNormSq L x +
    (1 / 2 : ℝ) * quadFormNormSq B (x - x_k)
theorem proxAugLagObj_def (x_k v_k : EuclideanSpace ℝ (Fin N × Fin d)) :
    proxAugLagObj f L B ρ x_k v_k = fun x ↦
      stackedObjective f x_k + ⟪gradient (stackedObjective f) x_k, x - x_k⟫ +
        ⟪v_k, (CFC.sqrt L).toEuclideanLin x⟫ + ρ / 2 * quadFormNormSq L x +
        (1 / 2 : ℝ) * quadFormNormSq B (x - x_k) := by rfl
@[simp, grind =] theorem proxAugLagObj_apply (x_k v_k x : EuclideanSpace ℝ (Fin N × Fin d)) :
    proxAugLagObj f L B ρ x_k v_k x =
      stackedObjective f x_k + ⟪gradient (stackedObjective f) x_k, x - x_k⟫ +
        ⟪v_k, (CFC.sqrt L).toEuclideanLin x⟫ + ρ / 2 * quadFormNormSq L x +
        (1 / 2 : ℝ) * quadFormNormSq B (x - x_k) := by rfl

/-- Dual ascent update $\mathbf{v}_{k+1} = \mathbf{v}_k + \rho \mathbf{L}^{1/2} \mathbf{x}_k$. -/
def dualAscentStep (v_k x_k : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) := v_k + ρ • (CFC.sqrt L).toEuclideanLin x_k
@[grind =] theorem dualAscentStep_def (v_k x_k : EuclideanSpace ℝ (Fin N × Fin d)) :
    dualAscentStep L ρ v_k x_k = v_k + ρ • (CFC.sqrt L).toEuclideanLin x_k := by rfl
@[simp, grind =] theorem dualAscentStep_apply (v_k x_k : EuclideanSpace ℝ (Fin N × Fin d))
    (p : Fin N × Fin d) :
    dualAscentStep L ρ v_k x_k p = v_k p + ρ * (CFC.sqrt L).toEuclideanLin x_k p := by rfl

end AugLagDefs

/-- On $\mathcal{S}$, the augmented Lagrangian reduces to $\tilde{f}(\mathbf{x})$. -/
theorem augLagrangian_of_mem_consensusSubspace {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin N × Fin d)} (hx : x ∈ consensusSubspace N d)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) :
    augLagrangian f L ρ x v = stackedObjective f x := by
  have hsqrt : (CFC.sqrt L).toEuclideanLin x = 0 := hL.sqrt_toEuclideanLin_eq_zero_iff.mpr hx
  have hquad : quadFormNormSq L x = 0 :=
    (quadFormNormSq_eq_zero_iff hL.posSemidef).mpr (hL.toEuclideanLin_eq_zero_iff.mpr hx)
  rw [augLagrangian_apply, hsqrt, hquad, inner_zero_right, mul_zero, add_zero, add_zero]

private lemma quadFormNormSq_add_sub {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hM : M.IsHermitian) (y u : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq M (y + u) - quadFormNormSq M y =
      2 * ⟪M.toEuclideanLin y, u⟫ + quadFormNormSq M u := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  rw [quadFormNormSq_def, quadFormNormSq_def, quadFormNormSq_def, map_add, inner_add_left,
    inner_add_right, inner_add_right, ← hsymm y u, real_inner_comm u (M.toEuclideanLin y)]; ring

private lemma quadFormNormSq_pos_of_posDef {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hM : M.PosDef) {z : EuclideanSpace ℝ (Fin N × Fin d)} (hz : z ≠ 0) :
    0 < quadFormNormSq M z := by
  rw [quadFormNormSq_def, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  exact hM.dotProduct_mulVec_pos fun h0 ↦ hz (by ext p; exact congrFun h0 p)

private lemma residual_add_toEuclideanLin_sub (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L B : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ : ℝ)
    (x_k v_k y : EuclideanSpace ℝ (Fin N × Fin d)) :
    gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
        ρ • L.toEuclideanLin y + B.toEuclideanLin (y - x_k) =
      (gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
          ρ • L.toEuclideanLin x_k) + (B + ρ • L).toEuclideanLin (y - x_k) := by
  have hBL : (B + ρ • L).toEuclideanLin (y - x_k) =
      B.toEuclideanLin (y - x_k) + ρ • L.toEuclideanLin y - ρ • L.toEuclideanLin x_k := by
    rw [map_add (Matrix.toLpLin 2 2), map_smul (Matrix.toLpLin 2 2), LinearMap.add_apply,
      LinearMap.smul_apply, map_sub L.toEuclideanLin, smul_sub]; abel
  rw [hBL]; abel

section ProxOpt

variable (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
  {L B : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} {ρ : ℝ}
  (hL : L.PosSemidef) (hB : B.IsSymm) (hPD : (B + ρ • L).PosDef)
  (x_k v_k : EuclideanSpace ℝ (Fin N × Fin d))
include hL hB hPD

/-- Exact quadratic completion of `proxAugLagObj` around the closed-form primal update. -/
theorem proxAugLagObj_sub_eq_half_quadFormNormSq (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    let xStar := x_k - ((B + ρ • L)⁻¹).toEuclideanLin
      (gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
        ρ • L.toEuclideanLin x_k)
    proxAugLagObj f L B ρ x_k v_k x - proxAugLagObj f L B ρ x_k v_k xStar =
      (1 / 2 : ℝ) * quadFormNormSq (B + ρ • L) (x - xStar) := by
  intro xStar
  set r := gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
    ρ • L.toEuclideanLin x_k
  set u := x - xStar
  have hsqrt_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L)).isHermitian
  have hstep : (B + ρ • L).toEuclideanLin (xStar - x_k) = -r := by
    rw [sub_sub_cancel_left, map_neg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      posDef_mul_inv hPD, Matrix.toLpLin_one, LinearMap.id_apply]
  have hfoc : gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
      ρ • L.toEuclideanLin xStar + B.toEuclideanLin (xStar - x_k) = 0 := by
    rw [residual_add_toEuclideanLin_sub, hstep, add_neg_cancel]
  have hqL := quadFormNormSq_add_sub hL.isHermitian xStar u
  have hqB := quadFormNormSq_add_sub (isHermitian_iff_isSymm_mat.mpr hB) (xStar - x_k) u
  have hv : ⟪v_k, (CFC.sqrt L).toEuclideanLin (xStar + u)⟫ -
      ⟪v_k, (CFC.sqrt L).toEuclideanLin xStar⟫ = ⟪(CFC.sqrt L).toEuclideanLin v_k, u⟫ := by
    rw [map_add, inner_add_right, add_sub_cancel_left, hsqrt_symm v_k u]
  have hg : ⟪gradient (stackedObjective f) x_k, (xStar - x_k) + u⟫ -
      ⟪gradient (stackedObjective f) x_k, xStar - x_k⟫ =
      ⟪gradient (stackedObjective f) x_k, u⟫ := by rw [inner_add_right, add_sub_cancel_left]
  have hlin : ⟪gradient (stackedObjective f) x_k, u⟫ + ⟪(CFC.sqrt L).toEuclideanLin v_k, u⟫ +
      ρ * ⟪L.toEuclideanLin xStar, u⟫ + ⟪B.toEuclideanLin (xStar - x_k), u⟫ = 0 := by
    rw [← real_inner_smul_left, ← inner_add_left, ← inner_add_left, ← inner_add_left, hfoc,
      inner_zero_left]
  have hquad : quadFormNormSq (B + ρ • L) u = quadFormNormSq B u + ρ * quadFormNormSq L u := by
    rw [quadFormNormSq_add_left, quadFormNormSq_smul_left]
  simp only [proxAugLagObj_apply]
  rw [show x - x_k = (xStar - x_k) + u by simp [u], (add_sub_cancel xStar x).symm]
  linear_combination hg + hv + (ρ / 2) * hqL + (1 / 2) * hqB + hlin - (1 / 2) * hquad

/-- Closed-form global minimizer characterization for `proxAugLagObj` over $\mathbb{R}^{N d}$. -/
theorem isMinOn_univ_proxAugLagObj_iff_eq (x_next : EuclideanSpace ℝ (Fin N × Fin d)) :
    IsMinOn (proxAugLagObj f L B ρ x_k v_k) univ x_next ↔
      x_next = x_k - ((B + ρ • L)⁻¹).toEuclideanLin
        (gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
          ρ • L.toEuclideanLin x_k) := by
  set xStar := x_k - ((B + ρ • L)⁻¹).toEuclideanLin
    (gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
      ρ • L.toEuclideanLin x_k)
  refine ⟨fun hmin ↦ ?_, fun heq ↦ ?_⟩
  · have hle : proxAugLagObj f L B ρ x_k v_k x_next ≤ proxAugLagObj f L B ρ x_k v_k xStar :=
      hmin (mem_univ xStar)
    have hdiff : proxAugLagObj f L B ρ x_k v_k x_next - proxAugLagObj f L B ρ x_k v_k xStar =
        (1 / 2 : ℝ) * quadFormNormSq (B + ρ • L) (x_next - xStar) :=
      proxAugLagObj_sub_eq_half_quadFormNormSq f hL hB hPD x_k v_k x_next
    by_contra hne; linarith [quadFormNormSq_pos_of_posDef hPD (sub_ne_zero.mpr hne)]
  · subst heq; intro x _
    change proxAugLagObj f L B ρ x_k v_k xStar ≤ proxAugLagObj f L B ρ x_k v_k x
    have hdiff : proxAugLagObj f L B ρ x_k v_k x - proxAugLagObj f L B ρ x_k v_k xStar =
        (1 / 2 : ℝ) * quadFormNormSq (B + ρ • L) (x - xStar) :=
      proxAugLagObj_sub_eq_half_quadFormNormSq f hL hB hPD x_k v_k x
    linarith [quadFormNormSq_nonneg hPD.posSemidef (x - xStar)]

/-- First-order optimality equivalence for `proxAugLagObj` over $\mathbb{R}^{N d}$. -/
theorem isMinOn_univ_proxAugLagObj_iff_foc (x_next : EuclideanSpace ℝ (Fin N × Fin d)) :
    IsMinOn (proxAugLagObj f L B ρ x_k v_k) univ x_next ↔
      gradient (stackedObjective f) x_k + (CFC.sqrt L).toEuclideanLin v_k +
        ρ • L.toEuclideanLin x_next + B.toEuclideanLin (x_next - x_k) = 0 := by
  rw [isMinOn_univ_proxAugLagObj_iff_eq f hL hB hPD x_k v_k x_next,
    residual_add_toEuclideanLin_sub]
  refine ⟨fun heq ↦ ?_, fun hfoc ↦ ?_⟩
  · rw [heq, sub_sub_cancel_left, map_neg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      posDef_mul_inv hPD, Matrix.toLpLin_one, LinearMap.id_apply, add_neg_cancel]
  · have h2 := congrArg (((B + ρ • L)⁻¹).toEuclideanLin) (eq_neg_of_add_eq_zero_right hfoc)
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, posDef_inv_mul hPD, Matrix.toLpLin_one,
      LinearMap.id_apply, map_neg] at h2
    rw [sub_eq_iff_eq_add.mp h2]; abel

/-- Unique existence of the global minimizer of `proxAugLagObj` over $\mathbb{R}^{N d}$. -/
theorem existsUnique_isMinOn_univ_proxAugLagObj :
    ∃! x_next : EuclideanSpace ℝ (Fin N × Fin d),
      IsMinOn (proxAugLagObj f L B ρ x_k v_k) univ x_next :=
  ⟨_, (isMinOn_univ_proxAugLagObj_iff_eq f hL hB hPD x_k v_k _).mpr rfl,
    fun y hy ↦ (isMinOn_univ_proxAugLagObj_iff_eq f hL hB hPD x_k v_k y).mp hy⟩

end ProxOpt

end ProxPrimalDual

/-! ### 2. Weight Matrix $\mathbf{G} = \alpha \mathbf{I}_{N d} - \beta \mathbf{L}$ and Spectral API
-/

section WeightMatrixG

variable {N d : ℕ}

section WeightDefs

variable (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (α β : ℝ)

/-- Distributed primal stepsize matrix $\mathbf{G} = \alpha \mathbf{I}_{N d} - \beta \mathbf{L}$. -/
def weightMatrixG : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  α • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) - β • L
@[grind =] theorem weightMatrixG_def :
    weightMatrixG L α β = α • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) - β • L := by rfl
@[grind =] theorem weightMatrixG_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    (weightMatrixG L α β).toEuclideanLin x = α • x - β • L.toEuclideanLin x := by
  simp [weightMatrixG_def]

/-- Largest eigenvalue $\bar{\lambda}_{\mathbf{G}} = \alpha -
\beta \underline{\lambda}_{\mathbf{L}}$ of $\mathbf{G}$ on $\mathcal{S}^\perp$ (for $\beta \ge 0$).
-/
def lambdaMaxG : ℝ := α - β * lambdaMinPosL L
@[grind =] theorem lambdaMaxG_def : lambdaMaxG L α β = α - β * lambdaMinPosL L := by rfl

/-- Smallest eigenvalue $\underline{\lambda}_{\mathbf{G}} = \alpha -
\beta \bar{\lambda}_{\mathbf{L}}$ of $\mathbf{G}$ on $\mathcal{S}^\perp$ (for $\beta \ge 0$). -/
def lambdaMinG : ℝ := α - β * lambdaMaxL L
@[grind =] theorem lambdaMinG_def : lambdaMinG L α β = α - β * lambdaMaxL L := by rfl

/-- Condition number $\kappa_{\mathbf{G}} = \bar{\lambda}_{\mathbf{G}} /
\underline{\lambda}_{\mathbf{G}}$ of $\mathbf{G}$ on $\mathcal{S}^\perp$. -/
def kappaG : ℝ := lambdaMaxG L α β / lambdaMinG L α β
@[grind =] theorem kappaG_def : kappaG L α β = lambdaMaxG L α β / lambdaMinG L α β := by rfl

/-- Matrix commutation $\mathbf{G}\mathbf{L} = \mathbf{L}\mathbf{G}$. -/
theorem weightMatrixG_mul_comm_self : weightMatrixG L α β * L = L * weightMatrixG L α β := by
  rw [weightMatrixG_def, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, mul_smul_comm]

end WeightDefs

/-- Symmetry of $\mathbf{G}$ when $\mathbf{L}$ is symmetric. -/
theorem weightMatrixG_isSymm {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : L.IsSymm)
    (α β : ℝ) : (weightMatrixG L α β).IsSymm :=
  weightMatrixG_def L α β ▸ (Matrix.isSymm_one.smul α).sub (hL.smul β)
theorem weightMatrixG_isHermitian {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : L.IsSymm)
    (α β : ℝ) : (weightMatrixG L α β).IsHermitian :=
  isHermitian_iff_isSymm_mat.mpr (weightMatrixG_isSymm hL α β)

section ConsensusAlgebraG

variable {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (α β : ℝ)
include hL

/-- Consensus action $\mathbf{J}\mathbf{G} = \alpha \mathbf{J}$. -/
@[simp, grind =] theorem projJ_mul_weightMatrixG :
    projJ N d * weightMatrixG L α β = α • projJ N d := by
  rw [weightMatrixG_def, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hL.projJ_mul, smul_zero,
    sub_zero]
/-- Consensus action $\mathbf{G}\mathbf{J} = \alpha \mathbf{J}$. -/
@[simp, grind =] theorem weightMatrixG_mul_projJ :
    weightMatrixG L α β * projJ N d = α • projJ N d := by
  rw [weightMatrixG_def, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hL.mul_projJ, smul_zero,
    sub_zero]
/-- Commutation $\mathbf{K}\mathbf{G} = \mathbf{G}\mathbf{K}$. -/
theorem projK_mul_weightMatrixG_comm :
    projK N d * weightMatrixG L α β = weightMatrixG L α β * projK N d := by
  rw [projK_def, sub_mul, mul_sub, one_mul, mul_one, projJ_mul_weightMatrixG hL,
    weightMatrixG_mul_projJ hL]
/-- Symmetry of $\mathbf{G}\mathbf{K}$. -/
theorem isSymm_weightMatrixG_mul_projK : (weightMatrixG L α β * projK N d).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, (projK_isSymm N d).eq,
    (weightMatrixG_isSymm hL.isSymm α β).eq, projK_mul_weightMatrixG_comm hL]
/-- Symmetry of $\mathbf{L}\mathbf{G}$. -/
theorem isSymm_mul_weightMatrixG : (L * weightMatrixG L α β).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, (weightMatrixG_isSymm hL.isSymm α β).eq, hL.isSymm.eq,
    weightMatrixG_mul_comm_self]
/-- Commutation $\mathbf{Q}\mathbf{G} = \mathbf{G}\mathbf{Q}$ with $\mathbf{Q} =
\mathbf{L}^\dagger$. -/
theorem pinvQ_mul_weightMatrixG_comm [NeZero N] :
    pinvQ L * weightMatrixG L α β = weightMatrixG L α β * pinvQ L := by
  rw [weightMatrixG_def, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, smul_mul_assoc, hL.pinvQ_mul_self, hL.mul_pinvQ_self]
/-- Symmetry of $\mathbf{Q}\mathbf{G}$. -/
theorem isSymm_pinvQ_mul_weightMatrixG [NeZero N] : (pinvQ L * weightMatrixG L α β).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, (weightMatrixG_isSymm hL.isSymm α β).eq,
    hL.pinvQ_isSymm.eq, pinvQ_mul_weightMatrixG_comm hL]

end ConsensusAlgebraG

section SpectralG

variable {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}

private abbrev eigIdxG (N d : ℕ) : Type := Fin (Fintype.card (Fin N × Fin d))
private def eigBasisG (hL : IsConsensusLaplacian L) :
    OrthonormalBasis (eigIdxG N d) ℝ (EuclideanSpace ℝ (Fin N × Fin d)) :=
  hL.isSymmetric_toEuclideanLin.eigenvectorBasis finrank_euclideanSpace
private def eigValG (hL : IsConsensusLaplacian L) : eigIdxG N d → ℝ :=
  hL.isSymmetric_toEuclideanLin.eigenvalues finrank_euclideanSpace
private lemma apply_L_eigBasisG (hL : IsConsensusLaplacian L) (k : eigIdxG N d) :
    L.toEuclideanLin (eigBasisG hL k) = eigValG hL k • eigBasisG hL k := by
  simp [eigBasisG, eigValG]

private lemma projK_eigBasisG_of_eq_zero [NeZero N] (hL : IsConsensusLaplacian L) {k : eigIdxG N d}
    (hk : eigValG hL k = 0) : (projK N d).toEuclideanLin (eigBasisG hL k) = 0 := by
  rw [projK_toEuclideanLin_eq_zero_iff, ← hL.toEuclideanLin_eq_zero_iff, apply_L_eigBasisG, hk,
    zero_smul]

private lemma projK_eigBasisG_of_ne_zero [NeZero N] (hL : IsConsensusLaplacian L) {k : eigIdxG N d}
    (hk : eigValG hL k ≠ 0) : (projK N d).toEuclideanLin (eigBasisG hL k) = eigBasisG hL k := by
  rw [projK_toEuclideanLin_eq_self_iff, Submodule.mem_orthogonal]; intro u hu
  have h0 : eigValG hL k * ⟪u, eigBasisG hL k⟫ = 0 := by
    rw [← real_inner_smul_right, ← apply_L_eigBasisG, ← hL.isSymmetric_toEuclideanLin u _,
      hL.toEuclideanLin_eq_zero_iff.mpr hu, inner_zero_left]
  exact (mul_eq_zero.mp h0).resolve_left hk

private lemma eigValG_bounds (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L)
    {k : eigIdxG N d} (hk : eigValG hL k ≠ 0) :
    lambdaMinPosL L ≤ eigValG hL k ∧ eigValG hL k ≤ lambdaMaxL L := by
  have : NeZero N := ⟨by omega⟩
  have hK : ‖(projK N d).toEuclideanLin (eigBasisG hL k)‖ ^ 2 = 1 := by
    rw [projK_eigBasisG_of_ne_zero hL hk, (eigBasisG hL).orthonormal.1 k, one_pow]
  have hQ : quadFormNormSq L (eigBasisG hL k) = eigValG hL k := by
    rw [quadFormNormSq_def, apply_L_eigBasisG, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (eigBasisG hL).orthonormal.1 k, one_pow, mul_one]
  have h1 := hL.lambdaMinPosL_mul_norm_projK_sq_le_quadFormNormSq hN hd (eigBasisG hL k)
  have h2 := hL.quadFormNormSq_le_lambdaMaxL_mul_norm_projK_sq hN hd (eigBasisG hL k)
  rw [hK, hQ, mul_one] at h1 h2; exact ⟨h1, h2⟩

private lemma apply_G_eigBasisG (hL : IsConsensusLaplacian L) (α β : ℝ) (k : eigIdxG N d) :
    (weightMatrixG L α β).toEuclideanLin (eigBasisG hL k) =
      (α - β * eigValG hL k) • eigBasisG hL k := by
  rw [weightMatrixG_toEuclideanLin_apply, apply_L_eigBasisG, smul_smul, sub_smul]

private lemma apply_pinvQ_eigBasisG [NeZero N] (hL : IsConsensusLaplacian L) (k : eigIdxG N d) :
    (pinvQ L).toEuclideanLin (eigBasisG hL k) = (eigValG hL k)⁻¹ • eigBasisG hL k := by
  rcases eq_or_ne (eigValG hL k) 0 with hk | hk
  · have hmem : eigBasisG hL k ∈ consensusSubspace N d := by
      rw [← hL.toEuclideanLin_eq_zero_iff, apply_L_eigBasisG, hk, zero_smul]
    have hJ : eigBasisG hL k = (projJ N d).toEuclideanLin (eigBasisG hL k) := by
      have hK0 := projK_toEuclideanLin_eq_zero_iff.mpr hmem
      rwa [projK_toEuclideanLin_eq_sub, sub_eq_zero] at hK0
    rw [hk, inv_zero, zero_smul]; conv_lhs => rw [hJ]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hL.pinvQ_mul_projJ, map_zero,
      LinearMap.zero_apply]
  · have hQL : (pinvQ L * L).toEuclideanLin (eigBasisG hL k) = eigBasisG hL k := by
      rw [hL.pinvQ_mul_self, projK_eigBasisG_of_ne_zero hL hk]
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, apply_L_eigBasisG, map_smul] at hQL
    simpa [smul_smul, inv_mul_cancel₀ hk] using congrArg (fun v ↦ (eigValG hL k)⁻¹ • v) hQL

private lemma apply_mul_eigBasisG {A B : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hL : IsConsensusLaplacian L) {wA wB : eigIdxG N d → ℝ}
    (hA : ∀ k, A.toEuclideanLin (eigBasisG hL k) = wA k • eigBasisG hL k)
    (hB : ∀ k, B.toEuclideanLin (eigBasisG hL k) = wB k • eigBasisG hL k) (k : eigIdxG N d) :
    (A * B).toEuclideanLin (eigBasisG hL k) = (wA k * wB k) • eigBasisG hL k := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hB k, map_smul, hA k, smul_smul, mul_comm]

private lemma apply_sq_eigBasisG {A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hL : IsConsensusLaplacian L) {wA : eigIdxG N d → ℝ}
    (hA : ∀ k, A.toEuclideanLin (eigBasisG hL k) = wA k • eigBasisG hL k) (k : eigIdxG N d) :
    (A ^ 2).toEuclideanLin (eigBasisG hL k) = (wA k ^ 2) • eigBasisG hL k := by
  rw [sq, apply_mul_eigBasisG hL hA hA, ← sq]

private def posEigFinsetG (hL : IsConsensusLaplacian L) : Finset (eigIdxG N d) :=
  @Finset.filter (eigIdxG N d) (fun k ↦ eigValG hL k ≠ 0) (Classical.decPred _) Finset.univ
private lemma mem_posEigFinsetG_iff (hL : IsConsensusLaplacian L) (k : eigIdxG N d) :
    k ∈ posEigFinsetG hL ↔ eigValG hL k ≠ 0 := by simp [posEigFinsetG]

private lemma quadFormNormSq_eq_sum_posEigG (hL : IsConsensusLaplacian L)
    {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} {w : eigIdxG N d → ℝ}
    (hw : ∀ k, M.toEuclideanLin (eigBasisG hL k) = w k • eigBasisG hL k)
    (hw0 : ∀ k, eigValG hL k = 0 → w k = 0) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq M x = ∑ k ∈ posEigFinsetG hL, w k * ⟪eigBasisG hL k, x⟫ ^ 2 := by
  rw [quadFormNormSq_def]; conv_lhs => rw [← (eigBasisG hL).sum_repr' x]
  rw [map_sum, inner_sum]
  have huniv : ∑ k, ⟪∑ i, ⟪eigBasisG hL i, x⟫ • eigBasisG hL i,
      M.toEuclideanLin (⟪eigBasisG hL k, x⟫ • eigBasisG hL k)⟫ =
      ∑ k, w k * ⟪eigBasisG hL k, x⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(eigBasisG hL).sum_repr' x, map_smul, hw k, smul_smul, real_inner_smul_right,
      real_inner_comm x (eigBasisG hL k)]; ring
  rw [huniv]
  refine (Finset.sum_subset (Finset.subset_univ (posEigFinsetG hL)) fun k _ hk ↦ ?_).symm
  rw [hw0 k (not_not.mp ((mem_posEigFinsetG_iff hL k).not.mp hk)), zero_mul]

private lemma apply_projK_eigBasisG [NeZero N] (hL : IsConsensusLaplacian L) (k : eigIdxG N d) :
    (projK N d).toEuclideanLin (eigBasisG hL k) =
      (if eigValG hL k = 0 then (0 : ℝ) else 1) • eigBasisG hL k := by
  rcases eq_or_ne (eigValG hL k) 0 with hk | hk
  · simp [hk, projK_eigBasisG_of_eq_zero hL hk]
  · simp [hk, projK_eigBasisG_of_ne_zero hL hk]

private lemma norm_projK_sq_eq_sum_posEigG [NeZero N] (hL : IsConsensusLaplacian L)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(projK N d).toEuclideanLin x‖ ^ 2 = ∑ k ∈ posEigFinsetG hL, ⟪eigBasisG hL k, x⟫ ^ 2 := by
  classical
  rw [← quadFormNormSq_projK x, quadFormNormSq_eq_sum_posEigG hL (apply_projK_eigBasisG hL)
    (fun _ hk ↦ by simp [hk]) x]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [(mem_posEigFinsetG_iff hL k).mp hk]

private lemma quadFormNormSq_ge_of_eigBasisG [NeZero N] (hL : IsConsensusLaplacian L)
    {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} {w : eigIdxG N d → ℝ} {c : ℝ}
    (hw : ∀ k, M.toEuclideanLin (eigBasisG hL k) = w k • eigBasisG hL k)
    (hw0 : ∀ k, eigValG hL k = 0 → w k = 0) (hc : ∀ k, eigValG hL k ≠ 0 → c ≤ w k)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    c * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤ quadFormNormSq M x := by
  rw [norm_projK_sq_eq_sum_posEigG hL x, quadFormNormSq_eq_sum_posEigG hL hw hw0 x, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (hc k ((mem_posEigFinsetG_iff hL k).mp hk)) (sq_nonneg _)

private lemma quadFormNormSq_le_of_eigBasisG [NeZero N] (hL : IsConsensusLaplacian L)
    {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} {w : eigIdxG N d → ℝ} {c : ℝ}
    (hw : ∀ k, M.toEuclideanLin (eigBasisG hL k) = w k • eigBasisG hL k)
    (hw0 : ∀ k, eigValG hL k = 0 → w k = 0) (hc : ∀ k, eigValG hL k ≠ 0 → w k ≤ c)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq M x ≤ c * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  rw [norm_projK_sq_eq_sum_posEigG hL x, quadFormNormSq_eq_sum_posEigG hL hw hw0 x, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (hc k ((mem_posEigFinsetG_iff hL k).mp hk)) (sq_nonneg _)

private lemma quadFormNormSq_le_mul_quadFormNormSq_LG (hL : IsConsensusLaplacian L)
    {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} {w : eigIdxG N d → ℝ} {α β c : ℝ}
    (hw : ∀ k, M.toEuclideanLin (eigBasisG hL k) = w k • eigBasisG hL k)
    (hw0 : ∀ k, eigValG hL k = 0 → w k = 0)
    (hc : ∀ k, eigValG hL k ≠ 0 → w k ≤ c * (eigValG hL k * (α - β * eigValG hL k)))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq M x ≤ c * quadFormNormSq (L * weightMatrixG L α β) x := by
  rw [quadFormNormSq_eq_sum_posEigG hL hw hw0 x,
    quadFormNormSq_eq_sum_posEigG hL
      (apply_mul_eigBasisG hL (apply_L_eigBasisG hL) (apply_G_eigBasisG hL α β))
      (fun _ hk ↦ by simp [hk]) x, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc k ((mem_posEigFinsetG_iff hL k).mp hk)) (sq_nonneg _)

/-- Positivity $\underline{\lambda}_{\mathbf{G}} > 0$ when $\beta \bar{\lambda}_{\mathbf{L}} <
\alpha$. -/
theorem lambdaMinG_pos {α β : ℝ} (hβα : β * lambdaMaxL L < α) : 0 < lambdaMinG L α β :=
  sub_pos.mpr hβα

/-- Identity $\|\mathbf{x}\|_{\mathbf{G}^2 \mathbf{K}}^2 = \|\mathbf{G}\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_sq_weightMatrixG_mul_projK [NeZero N] (hL : IsConsensusLaplacian L)
    (α β : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq ((weightMatrixG L α β) ^ 2 * projK N d) x =
      ‖(weightMatrixG L α β * projK N d).toEuclideanLin x‖ ^ 2 := by
  have hprod : (weightMatrixG L α β * projK N d) * (weightMatrixG L α β * projK N d) =
      (weightMatrixG L α β) ^ 2 * projK N d := by
    calc (weightMatrixG L α β * projK N d) * (weightMatrixG L α β * projK N d)
        = weightMatrixG L α β * (projK N d * weightMatrixG L α β) * projK N d := by simp [mul_assoc]
      _ = weightMatrixG L α β * (weightMatrixG L α β * projK N d) * projK N d := by
          rw [projK_mul_weightMatrixG_comm hL]
      _ = (weightMatrixG L α β) ^ 2 * projK N d := by simp [sq, mul_assoc]
  rw [← hprod, quadFormNormSq_mul_self_of_isSymm (isSymm_weightMatrixG_mul_projK hL α β)]

section NonnegBetaBounds

variable (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L)
include hN hd hL

private lemma eigVal_G_bounds (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) {k : eigIdxG N d}
    (hk : eigValG hL k ≠ 0) :
    lambdaMinG L α β ≤ α - β * eigValG hL k ∧ α - β * eigValG hL k ≤ lambdaMaxG L α β := by
  obtain ⟨hlo, hhi⟩ := eigValG_bounds hN hd hL hk
  rw [lambdaMinG_def, lambdaMaxG_def]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hhi hβ) α,
    sub_le_sub_left (mul_le_mul_of_nonneg_left hlo hβ) α⟩

/-- Spectral ordering $\underline{\lambda}_{\mathbf{G}} \le \bar{\lambda}_{\mathbf{G}}$ for
$N \ge 2$, $d > 0$, and $\beta \ge 0$. -/
theorem lambdaMinG_le_lambdaMaxG (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    lambdaMinG L α β ≤ lambdaMaxG L α β := by
  rw [lambdaMinG_def, lambdaMaxG_def]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hL.lambdaMinPosL_le_lambdaMaxL hN hd) hβ) α

/-- Upper bound $\bar{\lambda}_{\mathbf{G}} \le \alpha$ for $N \ge 2$, $d > 0$, and $\beta \ge 0$.
-/
theorem lambdaMaxG_le (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) : lambdaMaxG L α β ≤ α := by
  rw [lambdaMaxG_def]; linarith [mul_nonneg hβ (hL.lambdaMinPosL_pos hN hd).le]

/-- Lower Rayleigh bound $\underline{\lambda}_{\mathbf{G}} \|\mathbf{K}\mathbf{x}\|^2 \le
\|\mathbf{x}\|_{\mathbf{G}\mathbf{K}}^2$. -/
theorem lambdaMinG_mul_norm_projK_sq_le_quadFormNormSq (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    lambdaMinG L α β * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤
      quadFormNormSq (weightMatrixG L α β * projK N d) x := by
  have : NeZero N := ⟨by omega⟩
  exact quadFormNormSq_ge_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_G_eigBasisG hL α β) (apply_projK_eigBasisG hL))
    (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ by simpa [hk] using (eigVal_G_bounds hN hd hL α hβ hk).1) x

/-- Upper Rayleigh bound $\|\mathbf{x}\|_{\mathbf{G}\mathbf{K}}^2 \le \bar{\lambda}_{\mathbf{G}}
\|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_weightMatrixG_mul_projK_le (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq (weightMatrixG L α β * projK N d) x ≤
      lambdaMaxG L α β * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  exact quadFormNormSq_le_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_G_eigBasisG hL α β) (apply_projK_eigBasisG hL))
    (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ by simpa [hk] using (eigVal_G_bounds hN hd hL α hβ hk).2) x

section PosDefBounds

variable {α β : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
include hβ hβα

/-- Positivity $\bar{\lambda}_{\mathbf{G}} > 0$ for $N \ge 2$, $d > 0$, $\beta \ge 0$, and
$\beta \bar{\lambda}_{\mathbf{L}} < \alpha$. -/
theorem lambdaMaxG_pos : 0 < lambdaMaxG L α β :=
  (lambdaMinG_pos hβα).trans_le (lambdaMinG_le_lambdaMaxG hN hd hL α hβ)

/-- Condition number bound $\kappa_{\mathbf{G}} \ge 1$ on $\mathcal{S}^\perp$. -/
theorem one_le_kappaG : 1 ≤ kappaG L α β :=
  (one_le_div (lambdaMinG_pos hβα)).mpr (lambdaMinG_le_lambdaMaxG hN hd hL α hβ)

/-- Positive definiteness $\mathbf{G} \succ 0$ of $\mathbf{G} = \alpha \mathbf{I}_{N d} -
\beta \mathbf{L}$. -/
theorem posDef_weightMatrixG : (weightMatrixG L α β).PosDef := by
  have : NeZero N := ⟨by omega⟩
  have hα : 0 < α := (mul_nonneg hβ (hL.lambdaMaxL_pos hN hd).le).trans_lt hβα
  have hmin : 0 < α - β * lambdaMaxL L := sub_pos.mpr hβα
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (weightMatrixG_isHermitian hL.isSymm α β)
    fun v hv ↦ ?_
  let x : EuclideanSpace ℝ (Fin N × Fin d) := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0))
  have hinner : star v ⬝ᵥ (weightMatrixG L α β *ᵥ v) = quadFormNormSq (weightMatrixG L α β) x := by
    rw [quadFormNormSq_def, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]; rfl
  have hexp : quadFormNormSq (weightMatrixG L α β) x = α * ‖x‖ ^ 2 - β * quadFormNormSq L x := by
    rw [weightMatrixG_def, quadFormNormSq_sub_left, quadFormNormSq_smul_left, quadFormNormSq_one,
      quadFormNormSq_smul_left]
  have hL_ub := mul_le_mul_of_nonneg_left
    (hL.quadFormNormSq_le_lambdaMaxL_mul_norm_projK_sq hN hd x) hβ
  have hpyth := norm_sq_eq_projJ_add_projK x
  rw [hinner, hexp]
  rcases eq_or_lt_of_le (sq_nonneg ‖(projJ N d).toEuclideanLin x‖) with hJ0 | hJpos
  · have : 0 < ‖(projK N d).toEuclideanLin x‖ ^ 2 := by linarith
    nlinarith
  · nlinarith [sq_nonneg ‖(projK N d).toEuclideanLin x‖]

private lemma apply_invG_eigBasisG (k : eigIdxG N d) :
    ((weightMatrixG L α β)⁻¹).toEuclideanLin (eigBasisG hL k) =
      (α - β * eigValG hL k)⁻¹ • eigBasisG hL k := by
  have hPD := posDef_weightMatrixG hN hd hL hβ hβα
  have hne : α - β * eigValG hL k ≠ 0 := by
    rcases eq_or_ne (eigValG hL k) 0 with hk | hk
    · rw [hk, mul_zero, sub_zero]
      exact ((mul_nonneg hβ (hL.lambdaMaxL_pos hN hd).le).trans_lt hβα).ne'
    · exact ((lambdaMinG_pos hβα).trans_le (eigVal_G_bounds hN hd hL α hβ hk).1).ne'
  have h1 : ((weightMatrixG L α β)⁻¹ * weightMatrixG L α β).toEuclideanLin (eigBasisG hL k) =
      eigBasisG hL k := by rw [posDef_inv_mul hPD, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, apply_G_eigBasisG, map_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg (fun v ↦ (α - β * eigValG hL k)⁻¹ • v) h1

section PosDefBoundsVec

variable (x : EuclideanSpace ℝ (Fin N × Fin d))

/-- Upper bound $\|\mathbf{x}\|_{\mathbf{G}^2 \mathbf{K}}^2 \le \bar{\lambda}_{\mathbf{G}}^2
\|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_sq_weightMatrixG_mul_projK_le :
    quadFormNormSq ((weightMatrixG L α β) ^ 2 * projK N d) x ≤
      (lambdaMaxG L α β) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_le_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_sq_eigBasisG hL (apply_G_eigBasisG hL α β))
      (apply_projK_eigBasisG hL)) (fun _ hk ↦ by simp [hk]) (fun k hk ↦ ?_) x
  simp only [hk, ↓reduceIte, mul_one]
  obtain ⟨hlo, hhi⟩ := eigVal_G_bounds hN hd hL α hβ hk
  exact pow_le_pow_left₀ ((lambdaMinG_pos hβα).le.trans hlo) hhi 2

/-- Lower bound $\underline{\lambda}_{\mathbf{G}}^2 \|\mathbf{K}\mathbf{x}\|^2 \le
\|\mathbf{x}\|_{\mathbf{G}^2 \mathbf{K}}^2$. -/
theorem lambdaMinG_sq_mul_norm_projK_sq_le_quadFormNormSq :
    (lambdaMinG L α β) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤
      quadFormNormSq ((weightMatrixG L α β) ^ 2 * projK N d) x := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_ge_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_sq_eigBasisG hL (apply_G_eigBasisG hL α β))
      (apply_projK_eigBasisG hL)) (fun _ hk ↦ by simp [hk]) (fun k hk ↦ ?_) x
  simp only [hk, ↓reduceIte, mul_one]
  exact pow_le_pow_left₀ (lambdaMinG_pos hβα).le (eigVal_G_bounds hN hd hL α hβ hk).1 2

/-- Operator-norm bound $\|\mathbf{G}\mathbf{K}\mathbf{x}\| \le \bar{\lambda}_{\mathbf{G}}
\|\mathbf{K}\mathbf{x}\|$. -/
theorem norm_weightMatrixG_mul_projK_le :
    ‖(weightMatrixG L α β * projK N d).toEuclideanLin x‖ ≤
      lambdaMaxG L α β * ‖(projK N d).toEuclideanLin x‖ := by
  have : NeZero N := ⟨by omega⟩
  refine nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (lambdaMaxG_pos hN hd hL hβ hβα).le (norm_nonneg _)) ?_
  rw [← sq, ← sq, mul_pow, ← quadFormNormSq_sq_weightMatrixG_mul_projK hL α β x]
  exact quadFormNormSq_sq_weightMatrixG_mul_projK_le hN hd hL hβ hβα x

/-- Upper bound $\|\mathbf{x}\|_{\mathbf{G}^{-1}\mathbf{K}}^2 \le
\underline{\lambda}_{\mathbf{G}}^{-1} \|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_inv_weightMatrixG_mul_projK_le :
    quadFormNormSq ((weightMatrixG L α β)⁻¹ * projK N d) x ≤
      (lambdaMinG L α β)⁻¹ * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_le_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_invG_eigBasisG hN hd hL hβ hβα) (apply_projK_eigBasisG hL))
    (fun _ hk ↦ by simp [hk]) (fun k hk ↦ ?_) x
  simp only [hk, ↓reduceIte, mul_one]
  exact inv_anti₀ (lambdaMinG_pos hβα) (eigVal_G_bounds hN hd hL α hβ hk).1

/-- Upper bound $\|\mathbf{x}\|_{\mathbf{G}^{-2}\mathbf{K}}^2 \le
\underline{\lambda}_{\mathbf{G}}^{-2} \|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_sq_inv_weightMatrixG_mul_projK_le :
    quadFormNormSq (((weightMatrixG L α β)⁻¹) ^ 2 * projK N d) x ≤
      ((lambdaMinG L α β)⁻¹) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_le_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_sq_eigBasisG hL (apply_invG_eigBasisG hN hd hL hβ hβα))
      (apply_projK_eigBasisG hL)) (fun _ hk ↦ by simp [hk]) (fun k hk ↦ ?_) x
  simp only [hk, ↓reduceIte, mul_one]
  have hpos := lambdaMinG_pos hβα; obtain ⟨hlo, _⟩ := eigVal_G_bounds hN hd hL α hβ hk
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans hlo)) (inv_anti₀ hpos hlo) 2

/-- Operator-norm bound $\|\mathbf{G}^{-1}\mathbf{K}\mathbf{x}\| \le
\underline{\lambda}_{\mathbf{G}}^{-1} \|\mathbf{K}\mathbf{x}\|$. -/
theorem norm_inv_weightMatrixG_mul_projK_le :
    ‖((weightMatrixG L α β)⁻¹ * projK N d).toEuclideanLin x‖ ≤
      (lambdaMinG L α β)⁻¹ * ‖(projK N d).toEuclideanLin x‖ := by
  have : NeZero N := ⟨by omega⟩
  have hPD := posDef_weightMatrixG hN hd hL hβ hβα
  have hsymm_inv := isHermitian_iff_isSymm_mat.mp hPD.inv.isHermitian
  have hcomm : projK N d * (weightMatrixG L α β)⁻¹ = (weightMatrixG L α β)⁻¹ * projK N d := by
    calc projK N d * (weightMatrixG L α β)⁻¹
        = (weightMatrixG L α β)⁻¹ * (weightMatrixG L α β * projK N d) *
            (weightMatrixG L α β)⁻¹ := by rw [← mul_assoc, posDef_inv_mul hPD, one_mul]
      _ = ((weightMatrixG L α β)⁻¹ * projK N d) *
            (weightMatrixG L α β * (weightMatrixG L α β)⁻¹) := by
          rw [← projK_mul_weightMatrixG_comm hL]; simp [mul_assoc]
      _ = (weightMatrixG L α β)⁻¹ * projK N d := by rw [posDef_mul_inv hPD, mul_one]
  have hisSymm : ((weightMatrixG L α β)⁻¹ * projK N d).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, (projK_isSymm N d).eq, hsymm_inv.eq, hcomm]
  have hprod : ((weightMatrixG L α β)⁻¹ * projK N d) * ((weightMatrixG L α β)⁻¹ * projK N d) =
      ((weightMatrixG L α β)⁻¹) ^ 2 * projK N d := by
    calc ((weightMatrixG L α β)⁻¹ * projK N d) * ((weightMatrixG L α β)⁻¹ * projK N d)
        = (weightMatrixG L α β)⁻¹ * (projK N d * (weightMatrixG L α β)⁻¹) * projK N d := by
            simp [mul_assoc]
      _ = ((weightMatrixG L α β)⁻¹) ^ 2 * projK N d := by rw [hcomm]; simp [sq, mul_assoc]
  refine nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (inv_nonneg.mpr (lambdaMinG_pos hβα).le) (norm_nonneg _)) ?_
  rw [← sq, ← sq, mul_pow, ← quadFormNormSq_mul_self_of_isSymm hisSymm, hprod]
  exact quadFormNormSq_sq_inv_weightMatrixG_mul_projK_le hN hd hL hβ hβα x

/-- Lower bound $\underline{\lambda}_{\mathbf{L}} \underline{\lambda}_{\mathbf{G}}
\|\mathbf{K}\mathbf{x}\|^2 \le \|\mathbf{x}\|_{\mathbf{L}\mathbf{G}}^2$. -/
theorem lambdaMinPosL_mul_lambdaMinG_le_quadFormNormSq :
    lambdaMinPosL L * lambdaMinG L α β * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤
      quadFormNormSq (L * weightMatrixG L α β) x := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_ge_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_L_eigBasisG hL) (apply_G_eigBasisG hL α β))
    (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ mul_le_mul (eigValG_bounds hN hd hL hk).1 (eigVal_G_bounds hN hd hL α hβ hk).1
      (lambdaMinG_pos hβα).le
      ((hL.lambdaMinPosL_pos hN hd).le.trans (eigValG_bounds hN hd hL hk).1)) x

/-- Upper bound $\|\mathbf{x}\|_{\mathbf{L}\mathbf{G}}^2 \le \bar{\lambda}_{\mathbf{L}}
\bar{\lambda}_{\mathbf{G}} \|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_mul_weightMatrixG_le :
    quadFormNormSq (L * weightMatrixG L α β) x ≤
      lambdaMaxL L * lambdaMaxG L α β * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_le_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_L_eigBasisG hL) (apply_G_eigBasisG hL α β))
    (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ mul_le_mul (eigValG_bounds hN hd hL hk).2 (eigVal_G_bounds hN hd hL α hβ hk).2
      ((lambdaMinG_pos hβα).le.trans (eigVal_G_bounds hN hd hL α hβ hk).1)
      (hL.lambdaMaxL_pos hN hd).le) x

/-- Dominance $\|\mathbf{x}\|_{\mathbf{L}^2 \mathbf{G}}^2 \le \bar{\lambda}_{\mathbf{L}}
\|\mathbf{x}\|_{\mathbf{L}\mathbf{G}}^2$. -/
theorem quadFormNormSq_sq_mul_weightMatrixG_le :
    quadFormNormSq (L ^ 2 * weightMatrixG L α β) x ≤
      lambdaMaxL L * quadFormNormSq (L * weightMatrixG L α β) x :=
  quadFormNormSq_le_mul_quadFormNormSq_LG hL
    (apply_mul_eigBasisG hL (apply_sq_eigBasisG hL (apply_L_eigBasisG hL))
      (apply_G_eigBasisG hL α β)) (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ by
      have hμ_nn := (hL.lambdaMinPosL_pos hN hd).le.trans (eigValG_bounds hN hd hL hk).1
      have hG_nn := (lambdaMinG_pos hβα).le.trans (eigVal_G_bounds hN hd hL α hβ hk).1
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (eigValG_bounds hN hd hL hk).2 hμ_nn) hG_nn) x

/-- Dominance $\|\mathbf{x}\|_{\mathbf{L} \mathbf{G}^2}^2 \le \bar{\lambda}_{\mathbf{G}}
\|\mathbf{x}\|_{\mathbf{L}\mathbf{G}}^2$. -/
theorem quadFormNormSq_mul_sq_weightMatrixG_le :
    quadFormNormSq (L * (weightMatrixG L α β) ^ 2) x ≤
      lambdaMaxG L α β * quadFormNormSq (L * weightMatrixG L α β) x :=
  quadFormNormSq_le_mul_quadFormNormSq_LG hL
    (apply_mul_eigBasisG hL (apply_L_eigBasisG hL)
      (apply_sq_eigBasisG hL (apply_G_eigBasisG hL α β))) (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ by
      have hμ_nn := (hL.lambdaMinPosL_pos hN hd).le.trans (eigValG_bounds hN hd hL hk).1
      have hG_nn := (lambdaMinG_pos hβα).le.trans (eigVal_G_bounds hN hd hL α hβ hk).1
      have h1 := mul_le_mul_of_nonneg_right (eigVal_G_bounds hN hd hL α hβ hk).2
        (mul_nonneg hμ_nn hG_nn)
      linarith [show eigValG hL k * (α - β * eigValG hL k) ^ 2 =
        (α - β * eigValG hL k) * (eigValG hL k * (α - β * eigValG hL k)) by ring]) x

/-- Dominance $\|\mathbf{x}\|_{\mathbf{L}^2 \mathbf{G}^2}^2 \le \bar{\lambda}_{\mathbf{L}}
\bar{\lambda}_{\mathbf{G}} \|\mathbf{x}\|_{\mathbf{L}\mathbf{G}}^2$. -/
theorem quadFormNormSq_sq_mul_sq_weightMatrixG_le_mul :
    quadFormNormSq (L ^ 2 * (weightMatrixG L α β) ^ 2) x ≤
      lambdaMaxL L * lambdaMaxG L α β * quadFormNormSq (L * weightMatrixG L α β) x :=
  quadFormNormSq_le_mul_quadFormNormSq_LG hL
    (apply_mul_eigBasisG hL (apply_sq_eigBasisG hL (apply_L_eigBasisG hL))
      (apply_sq_eigBasisG hL (apply_G_eigBasisG hL α β))) (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ by
      have hμ_nn := (hL.lambdaMinPosL_pos hN hd).le.trans (eigValG_bounds hN hd hL hk).1
      have hG_nn := (lambdaMinG_pos hβα).le.trans (eigVal_G_bounds hN hd hL α hβ hk).1
      have hprod := mul_le_mul (eigValG_bounds hN hd hL hk).2 (eigVal_G_bounds hN hd hL α hβ hk).2
        hG_nn (hL.lambdaMaxL_pos hN hd).le
      have h1 := mul_le_mul_of_nonneg_right hprod (mul_nonneg hμ_nn hG_nn)
      linarith [show eigValG hL k ^ 2 * (α - β * eigValG hL k) ^ 2 =
        eigValG hL k * (α - β * eigValG hL k) * (eigValG hL k * (α - β * eigValG hL k)) by ring]) x

/-- Lower bound $\bar{\lambda}_{\mathbf{L}}^{-1} \underline{\lambda}_{\mathbf{G}}
\|\mathbf{K}\mathbf{x}\|^2 \le \|\mathbf{x}\|_{\mathbf{Q}\mathbf{G}}^2$. -/
theorem inv_lambdaMaxL_mul_lambdaMinG_le_quadFormNormSq_pinvQ :
    (lambdaMaxL L)⁻¹ * lambdaMinG L α β * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤
      quadFormNormSq (pinvQ L * weightMatrixG L α β) x := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_ge_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_pinvQ_eigBasisG hL) (apply_G_eigBasisG hL α β))
    (fun _ hk ↦ by simp [hk]) (fun k hk ↦ ?_) x
  have hμ_pos := (hL.lambdaMinPosL_pos hN hd).trans_le (eigValG_bounds hN hd hL hk).1
  exact mul_le_mul (inv_anti₀ hμ_pos (eigValG_bounds hN hd hL hk).2)
    (eigVal_G_bounds hN hd hL α hβ hk).1 (lambdaMinG_pos hβα).le (inv_nonneg.mpr hμ_pos.le)

/-- Upper bound $\|\mathbf{x}\|_{\mathbf{Q}\mathbf{G}}^2 \le \underline{\lambda}_{\mathbf{L}}^{-1}
\bar{\lambda}_{\mathbf{G}} \|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_pinvQ_mul_weightMatrixG_le :
    quadFormNormSq (pinvQ L * weightMatrixG L α β) x ≤
      (lambdaMinPosL L)⁻¹ * lambdaMaxG L α β * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_le_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_pinvQ_eigBasisG hL) (apply_G_eigBasisG hL α β))
    (fun _ hk ↦ by simp [hk]) (fun k hk ↦ ?_) x
  have hm_pos := hL.lambdaMinPosL_pos hN hd
  exact mul_le_mul (inv_anti₀ hm_pos (eigValG_bounds hN hd hL hk).1)
    (eigVal_G_bounds hN hd hL α hβ hk).2
    ((lambdaMinG_pos hβα).le.trans (eigVal_G_bounds hN hd hL α hβ hk).1)
    (inv_nonneg.mpr hm_pos.le)

/-- Upper bound $\|\mathbf{x}\|_{\mathbf{Q}^2 \mathbf{G}^2}^2 \le
\underline{\lambda}_{\mathbf{L}}^{-2} \bar{\lambda}_{\mathbf{G}}^2 \|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_sq_pinvQ_mul_sq_weightMatrixG_le :
    quadFormNormSq ((pinvQ L) ^ 2 * (weightMatrixG L α β) ^ 2) x ≤
      ((lambdaMinPosL L)⁻¹) ^ 2 * (lambdaMaxG L α β) ^ 2 * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  refine quadFormNormSq_le_of_eigBasisG hL
    (apply_mul_eigBasisG hL (apply_sq_eigBasisG hL (apply_pinvQ_eigBasisG hL))
      (apply_sq_eigBasisG hL (apply_G_eigBasisG hL α β))) (fun _ hk ↦ by simp [hk])
    (fun k hk ↦ ?_) x
  have hm_pos := hL.lambdaMinPosL_pos hN hd
  have hμ_pos := hm_pos.trans_le (eigValG_bounds hN hd hL hk).1
  have hG_nn := (lambdaMinG_pos hβα).le.trans (eigVal_G_bounds hN hd hL α hβ hk).1
  have hprod := mul_le_mul (inv_anti₀ hm_pos (eigValG_bounds hN hd hL hk).1)
    (eigVal_G_bounds hN hd hL α hβ hk).2 hG_nn (inv_nonneg.mpr hm_pos.le)
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hμ_pos.le) hG_nn) hprod 2

end PosDefBoundsVec

end PosDefBounds

/-! #### Stepsize Parameterization Identities -/

/-- Positivity of $\beta = (\bar{c}_\alpha \bar{g} - \bar{g}) / \underline{\lambda}_{\mathbf{L}}$.
-/
theorem div_lambdaMinPosL_pos {c_α gBar : ℝ} (hc₁ : 1 < c_α) (hg : 0 < gBar) :
    0 < (c_α * gBar - gBar) / lambdaMinPosL L := div_pos (by nlinarith) (hL.lambdaMinPosL_pos hN hd)
/-- Spectral feasibility $\beta \bar{\lambda}_{\mathbf{L}} < \alpha$ under $(\bar{c}_\alpha,
\bar{g})$. -/
theorem beta_mul_lambdaMaxL_lt_of_param {c_α gBar : ℝ} (hc₂ : (kappaL L - 1) * c_α < kappaL L)
    (hg : 0 < gBar) : (c_α * gBar - gBar) / lambdaMinPosL L * lambdaMaxL L < c_α * gBar := by
  have hm : lambdaMinPosL L ≠ 0 := (hL.lambdaMinPosL_pos hN hd).ne'
  have hrew : (c_α * gBar - gBar) / lambdaMinPosL L * lambdaMaxL L =
      (c_α - 1) * kappaL L * gBar := by rw [kappaL_def]; field_simp [hm]
  rw [hrew]; nlinarith
/-- Exact recovery $\bar{\lambda}_{\mathbf{G}} = \bar{g}$ under $(\bar{c}_\alpha, \bar{g})$. -/
theorem lambdaMaxG_param (c_α gBar : ℝ) :
    lambdaMaxG L (c_α * gBar) ((c_α * gBar - gBar) / lambdaMinPosL L) = gBar := by
  rw [lambdaMaxG_def, div_mul_cancel₀ _ (hL.lambdaMinPosL_pos hN hd).ne']; ring
/-- Closed form $\underline{\lambda}_{\mathbf{G}} = (\kappa_{\mathbf{L}} -
(\kappa_{\mathbf{L}} - 1)\bar{c}_\alpha)\bar{g}$. -/
theorem lambdaMinG_param (c_α gBar : ℝ) :
    lambdaMinG L (c_α * gBar) ((c_α * gBar - gBar) / lambdaMinPosL L) =
      (kappaL L - (kappaL L - 1) * c_α) * gBar := by
  rw [lambdaMinG_def, kappaL_def]; field_simp [(hL.lambdaMinPosL_pos hN hd).ne']; ring
/-- Positivity $\underline{\lambda}_{\mathbf{G}} > 0$ under $(\bar{c}_\alpha, \bar{g})$. -/
theorem lambdaMinG_param_pos {c_α gBar : ℝ} (hc₂ : (kappaL L - 1) * c_α < kappaL L)
    (hg : 0 < gBar) :
    0 < lambdaMinG L (c_α * gBar) ((c_α * gBar - gBar) / lambdaMinPosL L) :=
  lambdaMinG_pos (beta_mul_lambdaMaxL_lt_of_param hN hd hL hc₂ hg)
/-- Closed form $\kappa_{\mathbf{G}} = (\kappa_{\mathbf{L}} -
(\kappa_{\mathbf{L}} - 1)\bar{c}_\alpha)^{-1}$. -/
theorem kappaG_param {c_α gBar : ℝ} (hc₂ : (kappaL L - 1) * c_α < kappaL L) (hg : 0 < gBar) :
    kappaG L (c_α * gBar) ((c_α * gBar - gBar) / lambdaMinPosL L) =
      (kappaL L - (kappaL L - 1) * c_α)⁻¹ := by
  have hfac : kappaL L - (kappaL L - 1) * c_α ≠ 0 := (sub_pos.mpr hc₂).ne'
  rw [kappaG_def, lambdaMaxG_param hN hd hL, lambdaMinG_param hN hd hL]; field_simp [hg.ne', hfac]
/-- Positive definiteness $\mathbf{G} \succ 0$ under $(\bar{c}_\alpha, \bar{g})$. -/
theorem posDef_weightMatrixG_param {c_α gBar : ℝ} (hc₁ : 1 < c_α)
    (hc₂ : (kappaL L - 1) * c_α < kappaL L) (hg : 0 < gBar) :
    (weightMatrixG L (c_α * gBar) ((c_α * gBar - gBar) / lambdaMinPosL L)).PosDef :=
  posDef_weightMatrixG hN hd hL (div_lambdaMinPosL_pos hN hd hL hc₁ hg).le
    (beta_mul_lambdaMaxL_lt_of_param hN hd hL hc₂ hg)

end NonnegBetaBounds

end SpectralG

end WeightMatrixG


end Papers.arxiv_2511_02283

end
