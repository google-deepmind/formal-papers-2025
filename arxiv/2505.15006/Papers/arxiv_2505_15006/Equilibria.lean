module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phan Quoc Khanh, Le Ba Khiet, "On the
   Equilibria Computation of Set-Valued Lur'e Dynamical Systems", arXiv:2505.15006,
   https://arxiv.org/abs/2505.15006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ForwardBackwardForward
public import Papers.arxiv_2505_15006.Defs

import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import PaperLib.Optimization.GameTheory.InverseVariationalInequality
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

/-!
# Equilibria Computation for Set-Valued Lur'e Dynamical Systems (Section 3)

This module formalizes Section 3 of Phan Quoc Khanh and Le Ba Khiet, *On the Equilibria Computation
of Set-Valued Lur'e Dynamical Systems* (`arXiv:2505.15006`):

1. **Resolvent formula for $\mathcal{B} := (\mathcal{F}^{-1} + D)^{-1}$
   (Lemma 1)**:
   bounded linear invertibility and positive definiteness of $E := (\gamma I + D)^{-1}$
   (`invAddSmulOp`, `isPosDefWith_invAddSmulOp`) and the exact identity
   $J_{\gamma \mathcal{B}}(x) = E(\gamma J^E_{\mathcal{F}}(E x) + D x)$
   (`lemma1_resolvent_invAdd_iff`).
2. **Algorithm 1 and weak/strong convergence under Assumptions 1–3 (Theorem 1)**:
   maximal monotonicity of $G := C^*(\mathcal{F}^{-1} + D)^{-1} C$ via Pennanen's composition
   theorem (`isMaximalMonotone_adjointComp_invAdd`), equivalence of Lur'e equilibria with zeros of
   $P f + G$ (`isLureEquilibrium_iff_mem_zeroSet_precond`), Tseng's forward-backward-forward
   splitting (`alg1Midpoint`, `alg1Step`, `alg1Iter`), and weak/finite-dimensional strong
   convergence (`theorem1_alg1_weak_convergence`,
   `theorem1_alg1_strong_convergence_of_finiteDimensional`).
3. **General $P$-passive systems, Algorithm 2, and convergence under Assumptions 1' and 2–4**:
   kernel inclusion $\ker(D + D^*) \subseteq \ker(P B - C^*)$ (Lemma 2),
   semi-coercivity kernel characterization $\langle D y, y \rangle = 0 \implies y \in \ker(D + D^*)$
   (Lemma 3), single-valuedness and Lipschitz continuity of
   $g(x) = P f(x) + (P B - C^*)(\mathcal{F}^{-1} + D)^{-1}(C x)$ (Lemma 4),
   maximal monotonicity of $\mathcal{H} := P f + P B(\mathcal{F}^{-1} + D)^{-1} C$ via
   Kirszbraun extension and Minty's theorem (Lemma 5), and weak/strong convergence of the
   proximal point iteration $x_{n+1} = J_{\gamma \mathcal{H}}(x_n)$ (Algorithm 2 & Theorem 2).

## Main declarations

- `invAddSmulOp`, `isPosDefWith_invAddSmulOp`, `lemma1_resolvent_invAdd_iff`,
  `resolvent_invAdd_eq`.
- `isMaximalMonotone_invAdd`, `isMaximalMonotone_adjointComp_invAdd`,
  `isLureEquilibrium_iff_mem_zeroSet_precond`, `alg1Midpoint`, `alg1Step`, `alg1Iter`,
  `theorem1_alg1_weak_convergence`, `theorem1_alg1_strong_convergence_of_finiteDimensional`.
- `lemma2_ker_add_adjoint_subset_ker_sub`, `lemma3_mem_ker_add_adjoint_of_inner_eq_zero`,
  `lemma4_nonmonotonePart_singleValued_and_lipschitzOn`, `precondLureOp`,
  `lemma5_isMaximalMonotone_precondLureOp`, `alg2Iter`, `theorem2_alg2_weak_convergence`,
  `theorem2_alg2_strong_convergence_of_finiteDimensional`.

## Source correspondence

Anchored to `Khanh_Khiet_2025.tex` (`arXiv:2505.15006v1`, Section 3):
- Lemma 1 (compiled Lemma 3): `invAddSmulOp`, `isPosDefWith_invAddSmulOp`,
  `lemma1_resolvent_invAdd_iff`, `resolvent_invAdd_eq`.
- Algorithm 1 & Theorem 1 (compiled Theorem 4): `isMaximalMonotone_invAdd`,
  `isMaximalMonotone_adjointComp_invAdd`, `isLureEquilibrium_iff_mem_zeroSet_precond`,
  `alg1Midpoint`, `alg1Step`, `alg1Iter`, `alg1Midpoint_def`, `alg1Step_def`,
  `alg1Iter_zero`, `alg1Iter_succ`, `theorem1_alg1_weak_convergence`,
  `theorem1_alg1_strong_convergence_of_finiteDimensional`.
- Lemma 2 (compiled Lemma 5): `lemma2_ker_add_adjoint_subset_ker_sub`.
- Lemma 3 (compiled Lemma 6): `lemma3_mem_ker_add_adjoint_of_inner_eq_zero`.
- Lemma 4 (compiled Lemma 7): `lemma4_nonmonotonePart_singleValued_and_lipschitzOn`.
- Lemma 5 (compiled Lemma 8): `precondLureOp`, `lemma5_isMaximalMonotone_precondLureOp`.
- Algorithm 2 & Theorem 2 (compiled Theorem 9): `alg2Iter`, `theorem2_alg2_weak_convergence`,
  `theorem2_alg2_strong_convergence_of_finiteDimensional`.

## Formalization Notes

- `theorem1_alg1_weak_convergence` and `theorem1_alg1_strong_convergence_of_finiteDimensional`
  explicitly include `(equilibriumSet f B C D F).Nonempty`, `0 < γ`, and `γ * (‖P‖ * L_f) < 1`,
  which are tacitly required by Tseng's forward-backward-forward splitting theorem.
- `theorem2_alg2_weak_convergence` and `theorem2_alg2_strong_convergence_of_finiteDimensional`
  explicitly include `(equilibriumSet f B C D F).Nonempty` and `0 < γ` (stated in Algorithm 2).
- `lemma5_isMaximalMonotone_precondLureOp` extends the single-valued Lipschitz map $g$ from
  $\mathrm{dom}((\mathcal{F}^{-1} + D)^{-1} C)$ to all of $H_1$ via Kirszbraun's theorem before
  applying Minty's surjectivity characterization.
-/

public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2505_15006

/-! ### Lemma 1: Resolvent of $(\mathcal{F}^{-1} + D)^{-1}$ -/

section ResolventFormula

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₂] in
private lemma isStronglyMonotoneOperator_smul_id_add {γ : ℝ}
    {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D) :
    IsStronglyMonotoneOperator γ (γ • ContinuousLinearMap.id ℝ H₂ + D) := by
  intro u v
  rw [← map_sub, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [isPosSemidef_iff.mp hD (u - v)]

omit [CompleteSpace H₂] in
private lemma lipschitz_smul_id_add {γ : ℝ} (hγ : 0 < γ) (D : H₂ →L[ℝ] H₂) :
    LipschitzWith (Real.toNNReal (γ + ‖D‖)) (γ • ContinuousLinearMap.id ℝ H₂ + D) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, ← map_sub]
  calc ‖(γ • ContinuousLinearMap.id ℝ H₂ + D) (u - v)‖
      ≤ ‖γ • (u - v)‖ + ‖D (u - v)‖ := norm_add_le _ _
    _ ≤ γ * ‖u - v‖ + ‖D‖ * ‖u - v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγ.le]
        exact add_le_add_right (D.le_opNorm _) _
    _ = (γ + ‖D‖) * ‖u - v‖ := by ring

/-- Bounded linear inverse $E := (\gamma I + D)^{-1} : H_2 \to_L H_2$ for $\gamma > 0$ and positive
semidefinite $D : H_2 \to_L H_2$. -/
@[nolint defsWithUnderscore]
noncomputable def invAddSmulOp {γ : ℝ} (hγ : 0 < γ) {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D) :
    H₂ →L[ℝ] H₂ :=
  let e := (isStronglyMonotoneOperator_smul_id_add hD).toEquiv hγ (lipschitz_smul_id_add hγ D)
  LinearMap.mkContinuous
    { toFun := e.symm
      map_add' := fun y₁ y₂ ↦ by
        apply e.injective
        simp only [e, IsStronglyMonotoneOperator.apply_toEquiv_symm,
          IsStronglyMonotoneOperator.toEquiv_apply, map_add]
      map_smul' := fun a y ↦ by
        apply e.injective
        simp only [e, RingHom.id_apply, IsStronglyMonotoneOperator.apply_toEquiv_symm,
          IsStronglyMonotoneOperator.toEquiv_apply, map_smul] }
    γ⁻¹
    fun y ↦ by
      have h0 : e.symm 0 = 0 := by
        apply e.injective
        simp [e, IsStronglyMonotoneOperator.toEquiv_apply]
      have hlip := (isStronglyMonotoneOperator_smul_id_add hD).norm_toEquiv_symm_sub_le
        hγ (lipschitz_smul_id_add hγ D) y 0
      change ‖e.symm y‖ ≤ γ⁻¹ * ‖y‖
      simpa only [e, h0, sub_zero] using hlip

/-- Right inverse identity $(\gamma I + D)(E y) = y$. -/
theorem invAddSmulOp_apply_add_smul {γ : ℝ} (hγ : 0 < γ) {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D)
    (y : H₂) :
    (γ • ContinuousLinearMap.id ℝ H₂ + D) (invAddSmulOp hγ hD y) = y :=
  (isStronglyMonotoneOperator_smul_id_add hD).apply_toEquiv_symm
    hγ (lipschitz_smul_id_add hγ D) y

/-- Left inverse identity $E((\gamma I + D) x) = x$. -/
theorem invAddSmulOp_add_smul_apply {γ : ℝ} (hγ : 0 < γ) {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D)
    (x : H₂) :
    invAddSmulOp hγ hD ((γ • ContinuousLinearMap.id ℝ H₂ + D) x) = x :=
  (isStronglyMonotoneOperator_smul_id_add hD).toEquiv_symm_apply
    hγ (lipschitz_smul_id_add hγ D) x

/-- $E := (\gamma I + D)^{-1}$ is positive definite with modulus
$\gamma / (\gamma + \|D\|)^2 > 0$. -/
theorem isPosDefWith_invAddSmulOp {γ : ℝ} (hγ : 0 < γ)
    {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D) :
    IsPosDefWith (γ / (γ + ‖D‖) ^ 2) (invAddSmulOp hγ hD) := by
  rw [isPosDefWith_iff]
  have hden : 0 < γ + ‖D‖ := by linarith [norm_nonneg D]
  refine ⟨by positivity, fun y ↦ ?_⟩
  set x := invAddSmulOp hγ hD y
  have hxy : γ • x + D x = y := by
    simpa [add_apply] using invAddSmulOp_apply_add_smul hγ hD y
  have hy_norm : ‖y‖ ≤ (γ + ‖D‖) * ‖x‖ := by
    rw [← hxy]
    calc ‖γ • x + D x‖ ≤ ‖γ • x‖ + ‖D x‖ := norm_add_le _ _
      _ ≤ γ * ‖x‖ + ‖D‖ * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ.le]
          exact add_le_add_right (D.le_opNorm _) _
      _ = (γ + ‖D‖) * ‖x‖ := by ring
  have hy_sq : ‖y‖ ^ 2 ≤ (γ + ‖D‖) ^ 2 * ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hinner : γ * ‖x‖ ^ 2 ≤ ⟪invAddSmulOp hγ hD y, y⟫_ℝ := by
    calc γ * ‖x‖ ^ 2 ≤ γ * ‖x‖ ^ 2 + ⟪D x, x⟫_ℝ :=
          le_add_of_nonneg_right (isPosSemidef_iff.mp hD x)
      _ = ⟪γ • x + D x, x⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = ⟪y, x⟫_ℝ := by rw [hxy]
      _ = ⟪x, y⟫_ℝ := real_inner_comm x y
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith

/-- Maximal monotonicity of $\mathcal{B} := (\mathcal{F}^{-1} + D)^{-1}$ when $\mathcal{F}$ is
maximal monotone and $D$ is bounded linear and positive semidefinite. -/
theorem isMaximalMonotone_invAdd {F : H₂ → Set H₂} (hF : IsMaximalMonotone F)
    {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D) :
    IsMaximalMonotone (opInv (opAdd (opInv F) (ofFun D))) := by
  have hD_mono : IsMonotoneOperator D := fun u v ↦ by
    rw [← map_sub]
    exact isPosSemidef_iff.mp hD (u - v)
  have hD_lip : LipschitzWith ‖D‖₊ D := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact D.le_opNorm (u - v)
  exact (hF.opInv.add_ofFun_of_lipschitzWith hD_mono hD_lip).opInv

/-- **Lemma 1**: for maximal monotone $\mathcal{F}$, positive semidefinite
$D$, and $\gamma > 0$, letting $\mathcal{B} := (\mathcal{F}^{-1} + D)^{-1}$ and
$E := (\gamma I + D)^{-1}$, we have
$$y = J_{\gamma \mathcal{B}}(x) \iff y = E(\gamma J^E_{\mathcal{F}}(E x) + D x).$$ -/
theorem lemma1_resolvent_invAdd_iff {F : H₂ → Set H₂} (hF : IsMaximalMonotone F)
    {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D) {γ : ℝ} (hγ : 0 < γ) (x y : H₂) :
    y = resolvent (opInv (opAdd (opInv F) (ofFun D))) γ x ↔
      y = invAddSmulOp hγ hD
        (γ • metricResolvent (invAddSmulOp hγ hD) F (invAddSmulOp hγ hD x) + D x) := by
  set B_op := opInv (opAdd (opInv F) (ofFun D))
  set E := invAddSmulOp hγ hD
  have hB_max : IsMaximalMonotone B_op := isMaximalMonotone_invAdd hF hD
  have hE_pd := isPosDefWith_invAddSmulOp hγ hD
  rw [isPosDefWith_iff] at hE_pd
  have hE_pd' : ∀ w : H₂, (γ / (γ + ‖D‖) ^ 2) * ‖w‖ ^ 2 ≤ ⟪w, E w⟫_ℝ := fun w ↦ by
    rw [real_inner_comm]
    exact hE_pd.2 w
  set z := y + D (γ⁻¹ • (y - x))
  have hz_rel : E x - E z = γ⁻¹ • (x - y) := by
    have hzx : z - x = (γ • ContinuousLinearMap.id ℝ H₂ + D) (γ⁻¹ • (y - x)) := by
      dsimp only [z]
      rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_inv_smul₀ hγ.ne']
      abel
    have hEzx : E (z - x) = γ⁻¹ • (y - x) := by
      rw [hzx]
      exact invAddSmulOp_add_smul_apply hγ hD (γ⁻¹ • (y - x))
    rw [← map_sub, show x - z = -(z - x) by abel, map_neg, hEzx, ← smul_neg, neg_sub]
  have hy_z_iff : y = E (γ • z + D x) := by
    have hsum : γ • z + D x = (γ • ContinuousLinearMap.id ℝ H₂ + D) y := by
      dsimp only [z]
      rw [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_add, map_smul, smul_inv_smul₀ hγ.ne', map_sub]
      abel
    rw [hsum]
    exact (invAddSmulOp_add_smul_apply hγ hD y).symm
  rw [hB_max.eq_resolvent_iff_mem hγ]
  have hmem_iff : γ⁻¹ • (x - y) ∈ B_op y ↔ z = metricResolvent E F (E x) := by
    rw [hF.eq_metricResolvent_iff hE_pd.1 hE_pd', hz_rel]
    simp only [B_op, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff]
    constructor
    · rintro ⟨p, hp, q, rfl, hpq⟩
      have hp_eq : p = z := by
        dsimp only [z]
        have h1 : p = y - D (γ⁻¹ • (x - y)) := eq_sub_of_add_eq hpq
        rw [h1, show x - y = -(y - x) by abel, smul_neg, map_neg, sub_neg_eq_add]
      rwa [← hp_eq]
    · intro hFz
      refine ⟨z, hFz, D (γ⁻¹ • (x - y)), rfl, ?_⟩
      dsimp only [z]
      rw [show x - y = -(y - x) by abel, smul_neg, map_neg]
      abel
  rw [hmem_iff]
  constructor
  · intro hz_eq
    rw [hy_z_iff, hz_eq]
  · intro hy_eq
    have hlin := congrArg (γ • ContinuousLinearMap.id ℝ H₂ + D) hy_eq
    rw [hy_z_iff, invAddSmulOp_apply_add_smul hγ hD, invAddSmulOp_apply_add_smul hγ hD] at hlin
    have hdiff : γ • (z - metricResolvent E F (E x)) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (add_right_cancel hlin)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hγ.ne')

/-- Explicit formula $J_{\gamma \mathcal{B}}(x) = E(\gamma J^E_{\mathcal{F}}(E x) + D x)$ from
Lemma 1. -/
theorem resolvent_invAdd_eq {F : H₂ → Set H₂} (hF : IsMaximalMonotone F)
    {D : H₂ →L[ℝ] H₂} (hD : IsPosSemidef D) {γ : ℝ} (hγ : 0 < γ) (x : H₂) :
    resolvent (opInv (opAdd (opInv F) (ofFun D))) γ x =
      invAddSmulOp hγ hD
        (γ • metricResolvent (invAddSmulOp hγ hD) F (invAddSmulOp hγ hD x) + D x) :=
  ((lemma1_resolvent_invAdd_iff hF hD hγ x _).mpr rfl).symm

end ResolventFormula

/-! ### Algorithm 1 and Theorem 1 (Assumptions 1–3) -/

section Algorithm1

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Under Assumptions 2 and 3 and $D \ge 0$, $G := C^*(\mathcal{F}^{-1} + D)^{-1} C$ is maximal
monotone by Pennanen's composition theorem. -/
theorem isMaximalMonotone_adjointComp_invAdd {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂}
    {F : H₂ → Set H₂} (hD : IsPosSemidef D) (h2 : Assumption2 F) (h3 : Assumption3 C D F) :
    IsMaximalMonotone (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D)))) := by
  rw [assumption2_iff] at h2
  rw [assumption3_iff] at h3
  exact (isMaximalMonotone_invAdd h2 hD).adjointCompOp C h3

/-- Under Assumption 1, $x^*$ is an equilibrium of $(\mathcal{L})$ if and only if
$0 \in P f(x^*) + C^*(\mathcal{F}^{-1} + D)^{-1}(C x^*)$. -/
theorem isLureEquilibrium_iff_mem_zeroSet_precond {P : H₁ →L[ℝ] H₁} {L_f : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂}
    (h1 : Assumption1 P L_f f B C D) (x : H₁) :
    IsLureEquilibrium f B C D F x ↔
      x ∈ zeroSet (opAdd (ofFun (P ∘ f))
        (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D))))) := by
  rw [assumption1_iff] at h1
  have hP_pd := h1.2.2.2.1
  rw [isPosDef_iff] at hP_pd
  obtain ⟨cP, hcP, hP_lb⟩ := hP_pd
  have hP_inj : Function.Injective P := by
    intro u v huv
    have h0 : P (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hle := hP_lb (u - v)
    rw [h0, inner_zero_left] at hle
    have hsq0 : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))
  rw [isLureEquilibrium_iff, mem_zeroSet_iff, mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, hsum⟩
    refine ⟨P (f x), rfl, ContinuousLinearMap.adjoint C u, ⟨u, ?_, rfl⟩, ?_⟩
    · rw [mem_opInv_iff, mem_opAdd_iff]
      refine ⟨C x - D u, ?_, D u, rfl, sub_add_cancel _ _⟩
      rwa [mem_opInv_iff]
    · have hPB : (P.comp B) u = ContinuousLinearMap.adjoint C u := by
        rw [h1.2.2.2.2.1]
      rw [← hPB, ContinuousLinearMap.comp_apply, ← map_add, hsum, map_zero]
  · rintro ⟨_, rfl, _, ⟨u, hu, rfl⟩, hsum⟩
    rw [mem_opInv_iff, mem_opAdd_iff] at hu
    obtain ⟨p, hp, q, hq, hpq⟩ := hu
    rw [mem_ofFun_iff] at hq
    subst hq
    rw [mem_opInv_iff] at hp
    have hp_eq : p = C x - D u := eq_sub_of_add_eq hpq
    refine ⟨u, hp_eq ▸ hp, hP_inj ?_⟩
    have hPB : (P.comp B) u = ContinuousLinearMap.adjoint C u := by
      rw [h1.2.2.2.2.1]
    rw [map_add, ← ContinuousLinearMap.comp_apply, hPB, map_zero]
    exact hsum

/-- Midpoint step $y_n = J_{\gamma G}(x_n - \gamma P f(x_n))$ of Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def alg1Midpoint (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x : H₁) : H₁ :=
  fbfMidpoint (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D)))) (P ∘ f) γ x

/-- Full step $x_{n+1} = y_n - \gamma (P f(y_n) - P f(x_n))$ of Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def alg1Step (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x : H₁) : H₁ :=
  fbfStep (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D)))) (P ∘ f) γ x

/-- Iterate sequence $(x_n)_{n \ge 0}$ generated by Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def alg1Iter (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x₀ : H₁) : ℕ → H₁ :=
  fbfIter (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D)))) (P ∘ f) γ x₀

/-- Definitional unfolding of `alg1Midpoint`. -/
theorem alg1Midpoint_def (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x : H₁) :
    alg1Midpoint P f C D F γ x =
      fbfMidpoint (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D)))) (P ∘ f) γ x := by
  rfl

/-- Definitional unfolding of `alg1Step`. -/
theorem alg1Step_def (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x : H₁) :
    alg1Step P f C D F γ x =
      fbfStep (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D)))) (P ∘ f) γ x := by
  rfl

/-- Initial value of `alg1Iter`. -/
@[simp, grind =]
theorem alg1Iter_zero (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x₀ : H₁) :
    alg1Iter P f C D F γ x₀ 0 = x₀ := by
  rfl

/-- Recursive step of `alg1Iter`. -/
@[simp, grind =]
theorem alg1Iter_succ (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x₀ : H₁) (n : ℕ) :
    alg1Iter P f C D F γ x₀ (n + 1) = alg1Step P f C D F γ (alg1Iter P f C D F γ x₀ n) := by
  rfl

/-- **Theorem 1**: under Assumptions 1–3, for $0 < \gamma < (\|P\| L_f)^{-1}$ and
nonempty equilibrium set, the sequence $(x_n)$ generated by Algorithm 1 converges weakly to a
unique equilibrium point $x^*$ of the set-valued Lur'e dynamical system $(\mathcal{L})$. -/
theorem theorem1_alg1_weak_convergence {P : H₁ →L[ℝ] H₁} {L_f : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂}
    (h1 : Assumption1 P L_f f B C D) (h2 : Assumption2 F) (h3 : Assumption3 C D F)
    {γ : ℝ} (hγ : 0 < γ) (hγL : γ * (‖P‖ * L_f) < 1)
    (hzer : (equilibriumSet f B C D F).Nonempty) (x₀ : H₁) :
    ∃! xStar : H₁, IsLureEquilibrium f B C D F xStar ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H₁ (alg1Iter P f C D F γ x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ H₁ xStar)) := by
  have h1' := h1
  rw [assumption1_iff] at h1'
  have hG_max := isMaximalMonotone_adjointComp_invAdd h1'.2.2.2.2.2.2 h2 h3
  have hPf_lip : ∀ u v : H₁, ‖(P ∘ f) u - (P ∘ f) v‖ ≤ (‖P‖ * L_f) * ‖u - v‖ := fun u v ↦ by
    dsimp only [Function.comp_apply]
    rw [← map_sub]
    calc ‖P (f u - f v)‖ ≤ ‖P‖ * ‖f u - f v‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (L_f * ‖u - v‖) := mul_le_mul_of_nonneg_left (h1'.2.1 u v) (norm_nonneg P)
      _ = (‖P‖ * L_f) * ‖u - v‖ := by ring
  have hzer' :
      (zeroSet (opAdd (ofFun (P ∘ f))
        (adjointCompOp C (opInv (opAdd (opInv F) (ofFun D)))))).Nonempty := by
    obtain ⟨x, hx⟩ := hzer
    rw [mem_equilibriumSet_iff] at hx
    exact ⟨x, (isLureEquilibrium_iff_mem_zeroSet_precond h1 x).mp hx⟩
  obtain ⟨-, -, -, -, xStar, ⟨hx_mem, hx_weak, -⟩, _⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_fbfIter hG_max h1'.2.2.2.2.2.1
      (mul_nonneg (norm_nonneg P) h1'.1) hPf_lip hγ hγL hzer' x₀
  refine ⟨xStar, ⟨(isLureEquilibrium_iff_mem_zeroSet_precond h1 xStar).mpr hx_mem, hx_weak⟩, ?_⟩
  rintro z ⟨_, hz_weak⟩
  exact (toWeakSpace ℝ H₁).injective (tendsto_nhds_unique hz_weak hx_weak)

/-- Finite-dimensional strong convergence corollary of Theorem 1. -/
theorem theorem1_alg1_strong_convergence_of_finiteDimensional [FiniteDimensional ℝ H₁]
    {P : H₁ →L[ℝ] H₁} {L_f : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂}
    (h1 : Assumption1 P L_f f B C D) (h2 : Assumption2 F) (h3 : Assumption3 C D F)
    {γ : ℝ} (hγ : 0 < γ) (hγL : γ * (‖P‖ * L_f) < 1)
    (hzer : (equilibriumSet f B C D F).Nonempty) (x₀ : H₁) :
    ∃! xStar : H₁, IsLureEquilibrium f B C D F xStar ∧
      Tendsto (alg1Iter P f C D F γ x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_eq, hx_weak⟩, huniq⟩ :=
    theorem1_alg1_weak_convergence h1 h2 h3 hγ hγL hzer x₀
  have hx_strong : Tendsto (alg1Iter P f C D F γ x₀) atTop (𝓝 xStar) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  refine ⟨xStar, ⟨hx_eq, hx_strong⟩, fun z ⟨_, hz_strong⟩ ↦ ?_⟩
  exact tendsto_nhds_unique hz_strong hx_strong

end Algorithm1

/-! ### General $P$-Passive Systems: Lemmas 2–5, Algorithm 2, and Theorem 2 -/

section GeneralPassive

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Lemma 2**: under Assumption 1',
$\ker(D + D^*) \subseteq \ker(P B - C^*)$. -/
theorem lemma2_ker_add_adjoint_subset_ker_sub {P : H₁ →L[ℝ] H₁} {L_f c : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂}
    (h1p : Assumption1Prime P L_f c f B C D) :
    LinearMap.ker (D + ContinuousLinearMap.adjoint D).toLinearMap ≤
      LinearMap.ker (P.comp B - ContinuousLinearMap.adjoint C).toLinearMap := by
  rw [assumption1Prime_iff] at h1p
  have hP_pass := h1p.1
  rw [isPPassive_iff] at hP_pass
  intro y hy
  rw [LinearMap.mem_ker] at hy ⊢
  have hDy0 : ⟪D y, y⟫_ℝ = 0 := by
    have h0 : ⟪(D + ContinuousLinearMap.adjoint D) y, y⟫_ℝ = 0 := by
      change ⟪(D + ContinuousLinearMap.adjoint D).toLinearMap y, y⟫_ℝ = 0
      rw [hy, inner_zero_left]
    rw [add_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (D y) y] at h0
    linarith
  by_contra hne
  set yStar : H₁ := (P.comp B - ContinuousLinearMap.adjoint C) y
  have hyStar_pos : 0 < ‖yStar‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hstep : ∀ n : ℕ,
      (n + 1 : ℝ) * ‖yStar‖ ^ 2 ≤ ‖P‖ * L_f * ‖yStar‖ ^ 2 := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    let d : H₁ := -(((n + 1 : ℝ)⁻¹) • yStar)
    have hpass := hP_pass.2.2 d 0 y 0
    simp only [sub_zero, hDy0, add_zero] at hpass
    have h1 : ⟪P (f d - f 0), d⟫_ℝ ≤ ‖P‖ * L_f * ‖d‖ ^ 2 := by
      calc ⟪P (f d - f 0), d⟫_ℝ ≤ |⟪P (f d - f 0), d⟫_ℝ| := le_abs_self _
        _ ≤ ‖P (f d - f 0)‖ * ‖d‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖P‖ * ‖f d - f 0‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _)
        _ ≤ (‖P‖ * (L_f * ‖d - 0‖)) * ‖d‖ := by
            gcongr
            exact h1p.2.2.1 d 0
        _ = ‖P‖ * L_f * ‖d‖ ^ 2 := by rw [sub_zero]; ring
    have hd_norm : ‖d‖ ^ 2 = ((n + 1 : ℝ)⁻¹) ^ 2 * ‖yStar‖ ^ 2 := by
      dsimp only [d]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
    have h2 : ⟪yStar, d⟫_ℝ = -((n + 1 : ℝ)⁻¹ * ‖yStar‖ ^ 2) := by
      dsimp only [d]
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change 0 ≤ ⟪P (f d - f 0), d⟫_ℝ + ⟪yStar, d⟫_ℝ at hpass
    rw [h2] at hpass
    rw [hd_norm] at h1
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 0 ≤ ‖P‖ * L_f * (((n + 1 : ℝ)⁻¹) ^ 2 * ‖yStar‖ ^ 2) +
        -((n + 1 : ℝ)⁻¹ * ‖yStar‖ ^ 2))
      (sq_nonneg (n + 1 : ℝ))
    have hcalc : (n + 1 : ℝ) ^ 2 *
        (‖P‖ * L_f * (((n + 1 : ℝ)⁻¹) ^ 2 * ‖yStar‖ ^ 2) + -((n + 1 : ℝ)⁻¹ * ‖yStar‖ ^ 2)) =
        ‖P‖ * L_f * ‖yStar‖ ^ 2 - (n + 1 : ℝ) * ‖yStar‖ ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (‖P‖ * L_f)
  have hN_step := hstep N
  have hlt : ‖P‖ * L_f * ‖yStar‖ ^ 2 < (N + 1 : ℝ) * ‖yStar‖ ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) hyStar_pos
  linarith

/-- **Lemma 3**: if $D : H_2 \to_L H_2$ is semi-coercive, then
$\langle D y, y \rangle = 0 \implies y \in \ker(D + D^*)$. -/
theorem lemma3_mem_ker_add_adjoint_of_inner_eq_zero {c : ℝ} {D : H₂ →L[ℝ] H₂}
    (hsemi : IsSemiCoerciveWith c D) {y : H₂}
    (hy : ⟪D y, y⟫_ℝ = 0) :
    y ∈ LinearMap.ker (D + ContinuousLinearMap.adjoint D).toLinearMap := by
  rw [isSemiCoerciveWith_iff] at hsemi
  let S : H₂ →L[ℝ] H₂ := D + ContinuousLinearMap.adjoint D
  have hS_sym : ContinuousLinearMap.adjoint S = S := by
    simp [S, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  have hS_inner : ∀ z : H₂, ⟪S z, z⟫_ℝ = 2 * ⟪D z, z⟫_ℝ := fun z ↦ by
    simp only [S, add_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    ring
  let K : Submodule ℝ H₂ := LinearMap.ker S.toLinearMap
  have hK_closed : IsClosed (K : Set H₂) := S.isClosed_ker
  have hK_ne : (K : Set H₂).Nonempty := ⟨0, K.zero_mem⟩
  let y₁ : H₂ := Metric.nearestPointProj (K : Set H₂) y
  have hy₁_mem : y₁ ∈ K :=
    Metric.nearestPointProj_mem_of_mem_unpSet <| by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hK_ne hK_closed K.convex]; trivial
  have hy₁_vi :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hK_ne hK_closed K.convex y).2
  let y₂ : H₂ := y - y₁
  have hy₂_orth : y₂ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hle1 := hy₁_vi (y₁ + k) (K.add_mem hy₁_mem hk)
    have hle2 := hy₁_vi (y₁ - k) (K.sub_mem hy₁_mem hk)
    rw [add_sub_cancel_left] at hle1
    rw [sub_sub_cancel_left, inner_neg_right, neg_nonpos] at hle2
    rw [real_inner_comm]
    exact le_antisymm hle1 hle2
  let R : Submodule ℝ H₂ := LinearMap.range S.toLinearMap
  let Rcl : Submodule ℝ H₂ := R.topologicalClosure
  have hRcl_closed : IsClosed (Rcl : Set H₂) := R.isClosed_topologicalClosure
  have hR_orth : Rclᗮ ≤ K := by
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    rw [LinearMap.mem_ker]
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [inner_zero_right]
    have hSu : ⟪S u, w⟫_ℝ = 0 := hw (S u) (R.le_topologicalClosure ⟨u, rfl⟩)
    calc ⟪u, S.toLinearMap w⟫_ℝ = ⟪u, ContinuousLinearMap.adjoint S w⟫_ℝ := by rw [hS_sym]; rfl
      _ = ⟪S u, w⟫_ℝ := ContinuousLinearMap.adjoint_inner_right S u w
      _ = 0 := hSu
  have hy₂_cl : y₂ ∈ closure (Set.range S) := by
    have hle : Kᗮ ≤ Rclᗮᗮ := Submodule.orthogonal_le hR_orth
    have hmem := hle hy₂_orth
    rw [Submodule.orthogonal_orthogonal] at hmem
    exact hmem
  have hsemi_cl : ∀ z ∈ closure (Set.range S), c * ‖z‖ ^ 2 ≤ ⟪D z, z⟫_ℝ := by
    have hclosed_set : IsClosed {z : H₂ | c * ‖z‖ ^ 2 ≤ ⟪D z, z⟫_ℝ} :=
      isClosed_le (continuous_const.mul (continuous_norm.pow 2))
        (D.continuous.inner continuous_id)
    exact hclosed_set.closure_subset_iff.mpr fun z hz ↦ hsemi.2 z hz
  have hy₁_S : S y₁ = 0 := hy₁_mem
  have hy_eq : y = y₁ + y₂ := (add_sub_cancel y₁ y).symm
  have hSy : ⟪S y, y⟫_ℝ = ⟪S y₂, y₂⟫_ℝ := by
    have horth1 : ⟪S y₂, y₁⟫_ℝ = 0 := by
      calc ⟪S y₂, y₁⟫_ℝ = ⟪y₂, ContinuousLinearMap.adjoint S y₁⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right S y₂ y₁).symm
        _ = ⟪y₂, S y₁⟫_ℝ := by rw [hS_sym]
        _ = 0 := by rw [hy₁_S, inner_zero_right]
    rw [hy_eq, map_add, hy₁_S, zero_add, inner_add_right, horth1, zero_add]
  have hy₂_zero : y₂ = 0 := by
    have hle := hsemi_cl y₂ hy₂_cl
    have h0 : ⟪S y₂, y₂⟫_ℝ = 0 := by rw [← hSy, hS_inner, hy, mul_zero]
    have hS_y₂ : ⟪S y₂, y₂⟫_ℝ = 2 * ⟪D y₂, y₂⟫_ℝ := hS_inner y₂
    rw [h0] at hS_y₂
    have hDy₂ : ⟪D y₂, y₂⟫_ℝ = 0 := by linarith
    rw [hDy₂] at hle
    have hsq0 : ‖y₂‖ ^ 2 ≤ 0 := by nlinarith [hsemi.1]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg y₂])
  have hy_eq₁ : y = y₁ := by rw [hy_eq, hy₂_zero, add_zero]
  rwa [hy_eq₁]

/-- **Lemma 4**: under Assumptions 1' and 2,
$(P B - C^*)(\mathcal{F}^{-1} + D)^{-1}(C x)$ is single-valued on
$\mathrm{dom}((\mathcal{F}^{-1} + D)^{-1} C)$.
If moreover Assumption 4 holds with witness $y_0$, then the map
$g(x) := P f(x) + (P B - C^*)(y_0 + w_x)$ (for any $y_0 + w_x \in (\mathcal{F}^{-1} + D)^{-1}(C x)$)
is $L_g$-Lipschitz on $\mathrm{dom}((\mathcal{F}^{-1} + D)^{-1} C)$ with
$L_g = \|P\| L_f + \frac{\|C\| \|P B - C^*\|}{c}$. -/
theorem lemma4_nonmonotonePart_singleValued_and_lipschitzOn {P : H₁ →L[ℝ] H₁} {L_f c : ℝ}
    {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂}
    (h1p : Assumption1Prime P L_f c f B C D) (h2 : Assumption2 F) :
    (∀ (x : H₁) (u₁ u₂ : H₂),
      u₁ ∈ opInv (opAdd (opInv F) (ofFun D)) (C x) →
      u₂ ∈ opInv (opAdd (opInv F) (ofFun D)) (C x) →
      (P.comp B - ContinuousLinearMap.adjoint C) u₁ =
        (P.comp B - ContinuousLinearMap.adjoint C) u₂) ∧
    (∀ (y₀ : H₂),
      (∀ x : H₁, C x ∈ effectiveDomain (opInv (opAdd (opInv F) (ofFun D))) →
        ∃ w ∈ Set.range (D + ContinuousLinearMap.adjoint D),
          y₀ + w ∈ opInv (opAdd (opInv F) (ofFun D)) (C x)) →
      ∀ (x₁ x₂ : H₁) (w₁ w₂ : H₂),
        w₁ ∈ Set.range (D + ContinuousLinearMap.adjoint D) →
        w₂ ∈ Set.range (D + ContinuousLinearMap.adjoint D) →
        y₀ + w₁ ∈ opInv (opAdd (opInv F) (ofFun D)) (C x₁) →
        y₀ + w₂ ∈ opInv (opAdd (opInv F) (ofFun D)) (C x₂) →
        ‖(P (f x₁) + (P.comp B - ContinuousLinearMap.adjoint C) (y₀ + w₁)) -
          (P (f x₂) + (P.comp B - ContinuousLinearMap.adjoint C) (y₀ + w₂))‖ ≤
          (‖P‖ * L_f + ‖C‖ * ‖P.comp B - ContinuousLinearMap.adjoint C‖ / c) * ‖x₁ - x₂‖) := by
  have h1p' := h1p
  rw [assumption1Prime_iff] at h1p'
  rw [assumption2_iff] at h2
  have hD_psd : IsPosSemidef D := IsPPassive.isPosSemidef_D h1p'.1
  have hsemi := h1p'.2.2.2
  rw [isSemiCoerciveWith_iff] at hsemi
  have hmem_F : ∀ (x : H₁) (u : H₂),
      u ∈ opInv (opAdd (opInv F) (ofFun D)) (C x) → u ∈ F (C x - D u) := by
    intro x u hu
    rw [mem_opInv_iff, mem_opAdd_iff] at hu
    obtain ⟨p, hp, q, hq, hpq⟩ := hu
    rw [mem_ofFun_iff] at hq
    subst hq
    rw [mem_opInv_iff] at hp
    exact (eq_sub_of_add_eq hpq) ▸ hp
  refine ⟨fun x u₁ u₂ hu₁ hu₂ ↦ ?_, fun y₀ hy₀ x₁ x₂ w₁ w₂ hw₁ hw₂ hu₁ hu₂ ↦ ?_⟩
  · have hmono := h2.isSetMonotone (hmem_F x u₁ hu₁) (hmem_F x u₂ hu₂)
    have hsub : (C x - D u₁) - (C x - D u₂) = -D (u₁ - u₂) := by rw [map_sub]; abel
    rw [hsub, inner_neg_left, neg_nonneg, real_inner_comm] at hmono
    rw [real_inner_comm] at hmono
    have h0 : ⟪D (u₁ - u₂), u₁ - u₂⟫_ℝ = 0 :=
      le_antisymm hmono (isPosSemidef_iff.mp hD_psd (u₁ - u₂))
    have hker : u₁ - u₂ ∈ LinearMap.ker (P.comp B - ContinuousLinearMap.adjoint C).toLinearMap :=
      lemma2_ker_add_adjoint_subset_ker_sub h1p
        (lemma3_mem_ker_add_adjoint_of_inner_eq_zero h1p'.2.2.2 h0)
    rw [LinearMap.mem_ker] at hker
    exact sub_eq_zero.mp (by simpa [map_sub] using hker)
  · have hmono := h2.isSetMonotone (hmem_F x₁ (y₀ + w₁) hu₁) (hmem_F x₂ (y₀ + w₂) hu₂)
    have hdiff_u : (y₀ + w₁) - (y₀ + w₂) = w₁ - w₂ := add_sub_add_left_eq_sub _ _ _
    have hdiff_arg : (C x₁ - D (y₀ + w₁)) - (C x₂ - D (y₀ + w₂)) =
        C (x₁ - x₂) - D (w₁ - w₂) := by
      rw [← hdiff_u, map_sub, map_sub]
      abel
    rw [hdiff_u, hdiff_arg, inner_sub_left, real_inner_comm (w₁ - w₂) (C (x₁ - x₂))] at hmono
    have hrange_w : w₁ - w₂ ∈ Set.range (D + ContinuousLinearMap.adjoint D) := by
      obtain ⟨v₁, rfl⟩ := hw₁
      obtain ⟨v₂, rfl⟩ := hw₂
      exact ⟨v₁ - v₂, map_sub _ v₁ v₂⟩
    have hsemi_w : c * ‖w₁ - w₂‖ ^ 2 ≤ ⟪D (w₁ - w₂), w₁ - w₂⟫_ℝ := hsemi.2 _ hrange_w
    have hcs : ⟪w₁ - w₂, C (x₁ - x₂)⟫_ℝ ≤ ‖C‖ * ‖x₁ - x₂‖ * ‖w₁ - w₂‖ :=
      calc ⟪w₁ - w₂, C (x₁ - x₂)⟫_ℝ ≤ |⟪w₁ - w₂, C (x₁ - x₂)⟫_ℝ| := le_abs_self _
        _ ≤ ‖w₁ - w₂‖ * ‖C (x₁ - x₂)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w₁ - w₂‖ * (‖C‖ * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)
        _ = ‖C‖ * ‖x₁ - x₂‖ * ‖w₁ - w₂‖ := by ring
    have hw_bound : ‖w₁ - w₂‖ ≤ (‖C‖ / c) * ‖x₁ - x₂‖ := by
      by_cases hw_eq : w₁ - w₂ = 0
      · rw [hw_eq, norm_zero]
        positivity [hsemi.1]
      · have hpos : 0 < ‖w₁ - w₂‖ := norm_sub_pos_iff.mpr (sub_ne_zero.mp hw_eq)
        have h1 : c * ‖w₁ - w₂‖ ≤ ‖C‖ * ‖x₁ - x₂‖ := by
          nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀' hsemi.1]
        exact h1
    let M := P.comp B - ContinuousLinearMap.adjoint C
    have hvec : (P (f x₁) + M (y₀ + w₁)) - (P (f x₂) + M (y₀ + w₂)) =
        P (f x₁ - f x₂) + M (w₁ - w₂) := by
      rw [add_sub_add_comm, ← map_sub, ← map_sub, hdiff_u]
    rw [hvec]
    calc ‖P (f x₁ - f x₂) + M (w₁ - w₂)‖
        ≤ ‖P (f x₁ - f x₂)‖ + ‖M (w₁ - w₂)‖ := norm_add_le _ _
      _ ≤ ‖P‖ * ‖f x₁ - f x₂‖ + ‖M‖ * ‖w₁ - w₂‖ :=
          add_le_add (P.le_opNorm _) (M.le_opNorm _)
      _ ≤ ‖P‖ * (L_f * ‖x₁ - x₂‖) + ‖M‖ * ((‖C‖ / c) * ‖x₁ - x₂‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (h1p'.2.2.1 x₁ x₂) (norm_nonneg P))
            (mul_le_mul_of_nonneg_left hw_bound (norm_nonneg M))
      _ = (‖P‖ * L_f + ‖C‖ * ‖M‖ / c) * ‖x₁ - x₂‖ := by ring

/-- The preconditioned Lur'e operator $\mathcal{H} := P f + P B (\mathcal{F}^{-1} + D)^{-1} C$. -/
@[nolint defsWithUnderscore]
def precondLureOp (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (x : H₁) : Set H₁ :=
  opAdd (ofFun (P ∘ f))
    (fun z ↦ (P.comp B) '' opInv (opAdd (opInv F) (ofFun D)) (C z)) x

/-- **Lemma 5 (Section 3)**: under Assumptions 1', 2, 3, and 4,
$\mathcal{H} := P f + P B (\mathcal{F}^{-1} + D)^{-1} C$ is maximal monotone. -/
theorem lemma5_isMaximalMonotone_precondLureOp {P : H₁ →L[ℝ] H₁} {L_f c : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂}
    (h1p : Assumption1Prime P L_f c f B C D) (h2 : Assumption2 F) (h3 : Assumption3 C D F)
    (h4 : Assumption4 C D F) :
    IsMaximalMonotone (precondLureOp P f B C D F) := by
  have h1p' := h1p
  have h2' := h2
  rw [assumption1Prime_iff] at h1p'
  rw [assumption2_iff] at h2'
  rw [assumption4_iff] at h4
  have hP_pass := h1p'.1
  rw [isPPassive_iff] at hP_pass
  have hsemi := h1p'.2.2.2
  rw [isSemiCoerciveWith_iff] at hsemi
  set B_op := opInv (opAdd (opInv F) (ofFun D))
  set G := adjointCompOp C B_op
  have hD_psd : IsPosSemidef D := IsPPassive.isPosSemidef_D h1p'.1
  have hG_max : IsMaximalMonotone G := isMaximalMonotone_adjointComp_invAdd hD_psd h2 h3
  have hH_mono : IsSetMonotone (precondLureOp P f B C D F) := by
    intro x₁ x₂ z₁ z₂ hz₁ hz₂
    rw [precondLureOp, mem_opAdd_iff] at hz₁ hz₂
    obtain ⟨_, rfl, _, ⟨u₁, hu₁, rfl⟩, rfl⟩ := hz₁
    obtain ⟨_, rfl, _, ⟨u₂, hu₂, rfl⟩, rfl⟩ := hz₂
    have hF1 : u₁ ∈ F (C x₁ - D u₁) := by
      rw [mem_opInv_iff, mem_opAdd_iff] at hu₁
      obtain ⟨p, hp, q, hq, hpq⟩ := hu₁
      rw [mem_ofFun_iff] at hq; subst hq; rw [mem_opInv_iff] at hp
      exact (eq_sub_of_add_eq hpq) ▸ hp
    have hF2 : u₂ ∈ F (C x₂ - D u₂) := by
      rw [mem_opInv_iff, mem_opAdd_iff] at hu₂
      obtain ⟨p, hp, q, hq, hpq⟩ := hu₂
      rw [mem_ofFun_iff] at hq; subst hq; rw [mem_opInv_iff] at hp
      exact (eq_sub_of_add_eq hpq) ▸ hp
    have hmonoF := h2'.isSetMonotone hF1 hF2
    have harg : (C x₁ - D u₁) - (C x₂ - D u₂) = C (x₁ - x₂) - D (u₁ - u₂) := by
      rw [map_sub, map_sub]; abel
    rw [harg, inner_sub_left, real_inner_comm (u₁ - u₂) (C (x₁ - x₂))] at hmonoF
    have hpass := hP_pass.2.2 x₁ x₂ u₁ u₂
    have hdiff_z : (P (f x₁) + (P.comp B) u₁) - (P (f x₂) + (P.comp B) u₂) =
        P (f x₁ - f x₂) + (P.comp B) (u₁ - u₂) := by
      rw [map_sub, map_sub]; abel
    have hPB_split : (P.comp B) (u₁ - u₂) =
        (P.comp B - ContinuousLinearMap.adjoint C) (u₁ - u₂) +
          ContinuousLinearMap.adjoint C (u₁ - u₂) := by
      rw [sub_apply]; abel
    dsimp only [Function.comp_apply]
    rw [real_inner_comm _ (x₁ - x₂), hdiff_z, hPB_split, ← add_assoc, inner_add_left,
      inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    linarith
  obtain ⟨y₀, hy₀⟩ := h4
  let domS : Set H₁ := {x : H₁ | C x ∈ effectiveDomain B_op}
  let M : H₂ →L[ℝ] H₁ := P.comp B - ContinuousLinearMap.adjoint C
  let L_g : ℝ := ‖P‖ * L_f + ‖C‖ * ‖M‖ / c
  have hLg_nn : 0 ≤ L_g := by
    have hc_pos : 0 < c := hsemi.1
    positivity [h1p'.2.1]
  classical
  let g₀ : H₁ → H₁ := fun x ↦
    if hx : C x ∈ effectiveDomain B_op then
      P (f x) + M (y₀ + Classical.choose (hy₀ x hx))
    else 0
  have hg₀_eq : ∀ (x : H₁) (hx : C x ∈ effectiveDomain B_op),
      g₀ x = P (f x) + M (y₀ + Classical.choose (hy₀ x hx)) := fun x hx ↦ by
    simp only [g₀, hx, ↓reduceDIte]
  obtain ⟨hsingle, hlip_on⟩ := lemma4_nonmonotonePart_singleValued_and_lipschitzOn h1p h2
  have hg₀_lip : ∀ x₁ ∈ domS, ∀ x₂ ∈ domS, dist (g₀ x₁) (g₀ x₂) ≤ L_g * dist x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂
    rw [dist_eq_norm, dist_eq_norm, hg₀_eq x₁ hx₁, hg₀_eq x₂ hx₂]
    exact hlip_on y₀ hy₀ x₁ x₂ _ _
      (Classical.choose_spec (hy₀ x₁ hx₁)).1 (Classical.choose_spec (hy₀ x₂ hx₂)).1
      (Classical.choose_spec (hy₀ x₁ hx₁)).2 (Classical.choose_spec (hy₀ x₂ hx₂)).2
  obtain ⟨g, hg_lip, hg_eq⟩ := InnerProductSpace.exists_dist_le_mul_extension hLg_nn hg₀_lip
  have hH_eq : precondLureOp P f B C D F = opAdd (ofFun g) G := by
    funext x
    ext z
    rw [precondLureOp, mem_opAdd_iff, mem_opAdd_iff]
    constructor
    · rintro ⟨_, rfl, _, ⟨u, hu, rfl⟩, rfl⟩
      have hx : C x ∈ effectiveDomain B_op := ⟨u, hu⟩
      have hw_spec := Classical.choose_spec (hy₀ x hx)
      have hMu : M u = M (y₀ + Classical.choose (hy₀ x hx)) :=
        hsingle x u (y₀ + Classical.choose (hy₀ x hx)) hu hw_spec.2
      have hgx : g x = P (f x) + M (y₀ + Classical.choose (hy₀ x hx)) := by
        rw [hg_eq hx, hg₀_eq x hx]
      refine ⟨g x, rfl, ContinuousLinearMap.adjoint C u, ⟨u, hu, rfl⟩, ?_⟩
      rw [hgx, ← hMu]
      dsimp only [M, Function.comp_apply]
      rw [sub_apply]
      abel
    · rintro ⟨_, rfl, _, ⟨u, hu, rfl⟩, rfl⟩
      have hx : C x ∈ effectiveDomain B_op := ⟨u, hu⟩
      have hw_spec := Classical.choose_spec (hy₀ x hx)
      have hMu : M u = M (y₀ + Classical.choose (hy₀ x hx)) :=
        hsingle x u (y₀ + Classical.choose (hy₀ x hx)) hu hw_spec.2
      have hgx : g x = P (f x) + M (y₀ + Classical.choose (hy₀ x hx)) := by
        rw [hg_eq hx, hg₀_eq x hx]
      refine ⟨P (f x), rfl, (P.comp B) u, ⟨u, hu, rfl⟩, ?_⟩
      rw [hgx, ← hMu]
      dsimp only [M, Function.comp_apply]
      rw [sub_apply]
      abel
  rw [hH_eq]
  let gShift : H₁ → H₁ := fun x ↦ g x + L_g • x
  have hgShift_mono : IsMonotoneOperator gShift := by
    intro x₁ x₂
    have hlip := hg_lip x₁ x₂
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hcs : ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ ≥ -(L_g * ‖x₁ - x₂‖ ^ 2) := by
      have habs : |⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ| ≤ L_g * ‖x₁ - x₂‖ ^ 2 := by
        calc |⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ| ≤ ‖g x₁ - g x₂‖ * ‖x₁ - x₂‖ := abs_real_inner_le_norm _ _
          _ ≤ (L_g * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ :=
              mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ = L_g * ‖x₁ - x₂‖ ^ 2 := by ring
      linarith [neg_le_of_abs_le habs]
    dsimp only [gShift]
    rw [show (g x₁ + L_g • x₁) - (g x₂ + L_g • x₂) =
        (g x₁ - g x₂) + L_g • (x₁ - x₂) by rw [smul_sub]; abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hgShift_lip : LipschitzWith (Real.toNNReal (2 * L_g)) gShift := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
    have hlip := hg_lip x₁ x₂
    rw [dist_eq_norm, dist_eq_norm] at hlip
    dsimp only [gShift]
    rw [show (g x₁ + L_g • x₁) - (g x₂ + L_g • x₂) =
        (g x₁ - g x₂) + L_g • (x₁ - x₂) by rw [smul_sub]; abel]
    calc ‖(g x₁ - g x₂) + L_g • (x₁ - x₂)‖
        ≤ ‖g x₁ - g x₂‖ + ‖L_g • (x₁ - x₂)‖ := norm_add_le _ _
      _ ≤ L_g * ‖x₁ - x₂‖ + L_g * ‖x₁ - x₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hLg_nn]
          exact add_le_add_left hlip _
      _ = 2 * L_g * ‖x₁ - x₂‖ := by ring
  have hsum_max : IsMaximalMonotone (opAdd G (ofFun gShift)) :=
    hG_max.add_ofFun_of_lipschitzWith hgShift_mono hgShift_lip
  let lam : ℝ := L_g + 1
  have hlam_pos : 0 < lam := by linarith
  have hmono_op : IsSetMonotone (opAdd (ofFun g) G) := hH_eq ▸ hH_mono
  rw [isMaximalMonotone_iff_exists_range_add_smul_eq_univ hmono_op]
  refine ⟨lam, hlam_pos, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsum_max.surjective_id_add y
  rw [mem_opAdd_iff] at hx
  obtain ⟨u, hu, _, rfl, hsum_eq⟩ := hx
  refine ⟨x, ?_⟩
  rw [mem_opAdd_iff]
  refine ⟨g x, rfl, u, hu, ?_⟩
  have hlam_x : lam • x = L_g • x + x := by
    dsimp only [lam]
    rw [add_smul, one_smul]
  have h1 : g x + u = (u + gShift x + x) - lam • x := by
    rw [hlam_x]
    dsimp only [gShift]
    abel
  rw [h1, hsum_eq]
  abel

/-- Iterate sequence $(x_n)_{n \ge 0}$ generated by Algorithm 2:
$x_{n+1} = J_{\gamma \mathcal{H}}(x_n)$. -/
@[nolint defsWithUnderscore]
noncomputable def alg2Iter (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁)
    (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (γ : ℝ) (x₀ : H₁) : ℕ → H₁
  | 0 => x₀
  | n + 1 => resolvent (precondLureOp P f B C D F) γ (alg2Iter P f B C D F γ x₀ n)

/-- **Theorem 2 (Section 3)**: under Assumptions 1', 2, 3, and 4, for any $\gamma > 0$ and nonempty
equilibrium set, the proximal point sequence $x_{n+1} = J_{\gamma \mathcal{H}}(x_n)$ generated by
Algorithm 2 converges weakly to a unique equilibrium point $x^*$ of $(\mathcal{L})$. -/
theorem theorem2_alg2_weak_convergence {P : H₁ →L[ℝ] H₁} {L_f c : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂}
    (h1p : Assumption1Prime P L_f c f B C D) (h2 : Assumption2 F) (h3 : Assumption3 C D F)
    (h4 : Assumption4 C D F) {γ : ℝ} (hγ : 0 < γ)
    (hzer : (equilibriumSet f B C D F).Nonempty) (x₀ : H₁) :
    ∃! xStar : H₁, IsLureEquilibrium f B C D F xStar ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H₁ (alg2Iter P f B C D F γ x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ H₁ xStar)) := by
  have hH_max := lemma5_isMaximalMonotone_precondLureOp h1p h2 h3 h4
  have h1p' := h1p
  rw [assumption1Prime_iff] at h1p'
  have hP_pass := h1p'.1
  rw [isPPassive_iff] at hP_pass
  have hP_pd := hP_pass.2.1
  rw [isPosDef_iff] at hP_pd
  obtain ⟨cP, hcP, hP_lb⟩ := hP_pd
  have hP_inj : Function.Injective P := by
    intro u v huv
    have h0 : P (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hle := hP_lb (u - v)
    rw [h0, inner_zero_left] at hle
    have hsq0 : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))
  have hzer_iff :
      ∀ x : H₁, IsLureEquilibrium f B C D F x ↔ x ∈ zeroSet (precondLureOp P f B C D F) :=
    fun x ↦ by
      rw [isLureEquilibrium_iff, mem_zeroSet_iff, precondLureOp, mem_opAdd_iff]
      constructor
      · rintro ⟨u, hu, hsum⟩
        refine ⟨P (f x), rfl, (P.comp B) u, ⟨u, ?_, rfl⟩, ?_⟩
        · rw [mem_opInv_iff, mem_opAdd_iff]
          refine ⟨C x - D u, ?_, D u, rfl, sub_add_cancel _ _⟩
          rwa [mem_opInv_iff]
        · simp only [ContinuousLinearMap.comp_apply, ← map_add, hsum, map_zero]
      · rintro ⟨_, rfl, _, ⟨u, hu, rfl⟩, hsum⟩
        rw [mem_opInv_iff, mem_opAdd_iff] at hu
        obtain ⟨p, hp, q, hq, hpq⟩ := hu
        rw [mem_ofFun_iff] at hq; subst hq; rw [mem_opInv_iff] at hp
        have hp_eq : p = C x - D u := eq_sub_of_add_eq hpq
        refine ⟨u, hp_eq ▸ hp, hP_inj ?_⟩
        simp only [map_add, map_zero]
        exact hsum
  have hzer' : (zeroSet (precondLureOp P f B C D F)).Nonempty := by
    obtain ⟨x, hx⟩ := hzer
    rw [mem_equilibriumSet_iff] at hx
    exact ⟨x, (hzer_iff x).mp hx⟩
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_iterate_resolvent hH_max hzer' hγ
      (y := alg2Iter P f B C D F γ x₀) (fun _ ↦ rfl)
  refine ⟨xStar, ⟨(hzer_iff xStar).mpr hx_mem, hx_weak⟩, fun z ⟨_, hz_weak⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ H₁).injective (tendsto_nhds_unique hz_weak hx_weak)

/-- Finite-dimensional strong convergence corollary of Theorem 2. -/
theorem theorem2_alg2_strong_convergence_of_finiteDimensional [FiniteDimensional ℝ H₁]
    {P : H₁ →L[ℝ] H₁} {L_f c : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂}
    (h1p : Assumption1Prime P L_f c f B C D) (h2 : Assumption2 F) (h3 : Assumption3 C D F)
    (h4 : Assumption4 C D F) {γ : ℝ} (hγ : 0 < γ)
    (hzer : (equilibriumSet f B C D F).Nonempty) (x₀ : H₁) :
    ∃! xStar : H₁, IsLureEquilibrium f B C D F xStar ∧
      Tendsto (alg2Iter P f B C D F γ x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_eq, hx_weak⟩, huniq⟩ :=
    theorem2_alg2_weak_convergence h1p h2 h3 h4 hγ hzer x₀
  have hx_strong : Tendsto (alg2Iter P f B C D F γ x₀) atTop (𝓝 xStar) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  refine ⟨xStar, ⟨hx_eq, hx_strong⟩, fun z ⟨_, hz_strong⟩ ↦ ?_⟩
  exact tendsto_nhds_unique hz_strong hx_strong

end GeneralPassive

end Papers.arxiv_2505_15006
