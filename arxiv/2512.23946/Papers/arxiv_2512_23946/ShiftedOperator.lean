module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.HilbertSlabs
public import TauCeti.Analysis.Normed.Operator.Coercive

import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-!
# Shifted Operator $Y_\nu$, Riesz Representation, and Shifted Resolvent

Formalizes Proposition 3.1(ii) (`\label{PropOpe_P}`, `opYnuOp`, `existsUnique_opYnu_riesz`),
and Proposition 3.2(2) (`\label{PropOpe_S}`, compact self-adjoint shifted resolvent
`shiftedResolventOp` of $(-\mathcal{B}_k + M Q_k)^{-1} Q_k$), building on the Hilbert wrappers in
`Papers.arxiv_2512_23946.HilbertSlabs`. Unique $H^4((-1, 1))$ solvability of $Y_\nu \phi = f$
(Proposition 3.1(iii)) is in `ShiftedOperatorRegularity.lean`.

## Main declarations

* `shiftedBilinearCLM`, `isCoercive_shiftedBilinearCLM`, `opYnuOp`, `existsUnique_opYnu_riesz`:
  coercive shifted bilinear form $\mathcal{B}_\nu$ and Riesz operator $Y_\nu$ (Prop. 3.1(ii)).
* `exists_shiftedBilinearForm_sol`: weak Lax–Milgram solvability for `shiftedBilinearForm`.
* `shiftedResolventMap`, `shiftedResolventOp`, `isCompactOperator_shiftedResolventOp`,
  `isSymmetric_shiftedResolventOp`: compact self-adjoint shifted resolvent operator (Prop. 3.2(2)).

## Formalization notes

- `shiftedResolventOp` uses $(-\mathcal{B}_k + M Q_k)^{-1} Q_k$ (`shiftedBilinearForm k μ Ξ M`
  with $M \ge \mathrm{shiftedBilinearShift}\,\mu\,\Xi$) directly under standard Lean axioms,
  preserving all compactness and self-adjointness conclusions.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open scoped InnerProductSpace

/-! ### Coercive shifted form, Riesz operator $Y_\nu$, and shifted resolvent -/

/-- Continuous bilinear form on `H2ZeroHilbert` representing `shiftedBilinearForm k μ Ξ M`. -/
def shiftedBilinearCLM (k μ : ℝ) (Ξ : ℝ × ℝ) (M : ℝ) :
    H2ZeroHilbert →L[ℝ] H2ZeroHilbert →L[ℝ] ℝ :=
  let hC := exists_bounded_shiftedBilinearForm k μ M Ξ
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ shiftedBilinearForm k μ Ξ M u.toSlab v.toSlab
          map_add' := fun _ _ ↦ shiftedBilinearForm_add_right _ _ _ _ _ _ _
          map_smul' := fun _ _ ↦ by
            rw [H2ZeroHilbert.toSlab_smul, smul_eq_mul]; exact shiftedBilinearForm_smul_right .. }
      map_add' := fun _ _ ↦ by ext; exact shiftedBilinearForm_add_left _ _ _ _ _ _ _
      map_smul' := fun _ _ ↦ by ext; exact shiftedBilinearForm_smul_left _ _ _ _ _ _ _ }
    hC.choose fun u v ↦ by
      change |shiftedBilinearForm k μ Ξ M u.toSlab v.toSlab| ≤ _
      rw [H2ZeroHilbert.norm_toSlab u, H2ZeroHilbert.norm_toSlab v]; exact hC.choose_spec.2 _ _

/-- Pointwise evaluation of `shiftedBilinearCLM`. -/
theorem shiftedBilinearCLM_apply (k μ : ℝ) (Ξ : ℝ × ℝ) (M : ℝ) (u v : H2ZeroHilbert) :
    shiftedBilinearCLM k μ Ξ M u v = shiftedBilinearForm k μ Ξ M u.toSlab v.toSlab := by
  unfold shiftedBilinearCLM
  simp only [LinearMap.mkContinuous₂_apply]; rfl

/-- Coercivity of `shiftedBilinearCLM k μ Ξ M` for `0 < μ` and `shiftedBilinearShift μ Ξ ≤ M`. -/
theorem isCoercive_shiftedBilinearCLM {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) :
    IsCoercive (shiftedBilinearCLM k μ Ξ M) :=
  let ⟨c, hc, hle⟩ := exists_coercive_shiftedBilinearForm (k := k) (Ξ := Ξ) hμ hM
  ⟨c, hc, fun u ↦ by
    rw [shiftedBilinearCLM_apply, mul_assoc, ← sq, H2ZeroHilbert.norm_toSlab u]
    exact hle u.toSlab⟩

/-- **Proposition 3.1(ii) (`\label{PropOpe_P}`)**: continuous linear operator
$Y_\nu : \tilde{H}^2((-1, 1)) \to \tilde{H}^2((-1, 1))$ representing $\mathcal{B}_\nu$ via Riesz. -/
def opYnuOp (k μ ν : ℝ) (Ξ : ℝ × ℝ) : H2ZeroHilbert →L[ℝ] H2ZeroHilbert :=
  (((InnerProductSpace.toDual ℝ H2ZeroHilbert).symm :
    StrongDual ℝ H2ZeroHilbert →L⋆[ℝ] H2ZeroHilbert)).comp (shiftedBilinearCLM k μ Ξ ν)

/-- Inner-product representation $\langle Y_\nu \vartheta, \varrho \rangle =
\mathcal{B}_\nu(\vartheta, \varrho)$ for `opYnuOp`. -/
theorem inner_opYnuOp (k μ ν : ℝ) (Ξ : ℝ × ℝ) (ϑ ϱ : H2ZeroHilbert) :
    ⟪opYnuOp k μ ν Ξ ϑ, ϱ⟫_ℝ = shiftedBilinearForm k μ Ξ ν ϑ.toSlab ϱ.toSlab := by
  rw [opYnuOp, ContinuousLinearMap.comp_apply]
  exact (InnerProductSpace.toDual_symm_apply).trans (shiftedBilinearCLM_apply k μ Ξ ν ϑ ϱ)

/-- **Proposition 3.1(ii) (`\label{PropOpe_P}`)**: existence and uniqueness of
$Y_\nu \in \mathcal{L}(\tilde{H}^2)$ with
$\mathcal{B}_\nu(\vartheta, \varrho) = \langle Y_\nu \vartheta, \varrho \rangle$. -/
theorem existsUnique_opYnu_riesz (k μ ν : ℝ) (Ξ : ℝ × ℝ) :
    ∃! T : H2ZeroHilbert →L[ℝ] H2ZeroHilbert,
      ∀ ϑ ϱ : H2ZeroHilbert,
        shiftedBilinearForm k μ Ξ ν ϑ.toSlab ϱ.toSlab = ⟪T ϑ, ϱ⟫_ℝ :=
  ⟨opYnuOp k μ ν Ξ, fun ϑ ϱ ↦ (inner_opYnuOp k μ ν Ξ ϑ ϱ).symm, fun _ hT ↦
    ContinuousLinearMap.ext fun ϑ ↦ ext_inner_right ℝ fun ϱ ↦
      (hT ϑ ϱ).symm.trans (inner_opYnuOp k μ ν Ξ ϑ ϱ).symm⟩

/-- Weak solution map $(-\mathcal{B}_k + M Q_k)^{-1} Q_k : \tilde{H}^1_k \to \tilde{H}^2$. -/
def shiftedResolventMap {k μ M : ℝ} {Ξ : ℝ × ℝ} (hμ : 0 < μ)
    (hM : shiftedBilinearShift μ Ξ ≤ M) : H1ZeroHilbert k →L[ℝ] H2ZeroHilbert :=
  (isCoercive_shiftedBilinearCLM (k := k) hμ hM).formSolutionMap (embeddingH2ToH1 k)

/-- **Proposition 3.2(2) (`\label{PropOpe_S}`)**: shifted resolvent operator
$(-\mathcal{B}_k + M Q_k)^{-1} Q_k : \tilde{H}^1_k \to \tilde{H}^1_k$. -/
def shiftedResolventOp {k μ M : ℝ} {Ξ : ℝ × ℝ} (hμ : 0 < μ)
    (hM : shiftedBilinearShift μ Ξ ≤ M) : H1ZeroHilbert k →L[ℝ] H1ZeroHilbert k :=
  (isCoercive_shiftedBilinearCLM (k := k) hμ hM).formSolutionOperator (embeddingH2ToH1 k)

/-- Factorization of `shiftedResolventOp` through `embeddingH2ToH1` and `shiftedResolventMap`. -/
theorem shiftedResolventOp_eq_embedding {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) (h : H1ZeroHilbert k) :
    shiftedResolventOp hμ hM h = embeddingH2ToH1 k (shiftedResolventMap hμ hM h) := by
  unfold shiftedResolventOp shiftedResolventMap
  exact (isCoercive_shiftedBilinearCLM (k := k) hμ hM).formSolutionOperator_apply
    (embeddingH2ToH1 k) h

/-- Weak variational characterization of `shiftedResolventMap`. -/
theorem shiftedResolventMap_variational {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) (h : H1ZeroHilbert k) (θ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M (shiftedResolventMap hμ hM h).toSlab θ =
      ⟪h, embeddingH2ToH1 k ⟨θ⟩⟫_ℝ := by
  unfold shiftedResolventMap
  rw [← shiftedBilinearCLM_apply]
  exact (isCoercive_shiftedBilinearCLM (k := k) hμ hM).apply_formSolutionMap
    (embeddingH2ToH1 k) h ⟨θ⟩

/-- Weak variational identity for `shiftedResolventMap` on $f \in \tilde{H}^2((-1, 1))$. -/
theorem shiftedResolventMap_variational_slab {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) (f θ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M
      (shiftedResolventMap hμ hM (embeddingH2ToH1 k ⟨f⟩)).toSlab θ = dirichletForm k f θ :=
  (shiftedResolventMap_variational hμ hM (embeddingH2ToH1 k ⟨f⟩) θ).trans
    (inner_embeddingH2ToH1 k ⟨f⟩ ⟨θ⟩)

/-- **Proposition 3.2(2) (`\label{PropOpe_S}`)**: compactness of `shiftedResolventOp`. -/
theorem isCompactOperator_shiftedResolventOp {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) :
    IsCompactOperator (shiftedResolventOp (k := k) hμ hM) := by
  unfold shiftedResolventOp
  exact (isCoercive_shiftedBilinearCLM (k := k) hμ hM).isCompactOperator_formSolutionOperator
    (isCompactOperator_embeddingH2ToH1 k)

/-- **Proposition 3.2(2) (`\label{PropOpe_S}`)**: symmetry of `shiftedResolventOp`. -/
theorem isSymmetric_shiftedResolventOp {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) :
    LinearMap.IsSymmetric
      ((shiftedResolventOp (k := k) hμ hM : H1ZeroHilbert k →L[ℝ] H1ZeroHilbert k) :
        H1ZeroHilbert k →ₗ[ℝ] H1ZeroHilbert k) := by
  unfold shiftedResolventOp
  exact (isCoercive_shiftedBilinearCLM (k := k) hμ hM).isSymmetric_formSolutionOperator
    (embeddingH2ToH1 k) fun u v ↦ by
      simp only [shiftedBilinearCLM_apply]; exact shiftedBilinearForm_symm k μ Ξ M _ _

/-- Explicit inner-product symmetry of `shiftedResolventOp` on `H1ZeroHilbert k`. -/
theorem inner_shiftedResolventOp_comm {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) (u v : H1ZeroHilbert k) :
    ⟪shiftedResolventOp hμ hM u, v⟫_ℝ = ⟪u, shiftedResolventOp hμ hM v⟫_ℝ :=
  isSymmetric_shiftedResolventOp hμ hM u v

/-- Nonnegativity of `shiftedResolventOp` on `H1ZeroHilbert k`. -/
theorem inner_self_shiftedResolventOp_nonneg {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) (u : H1ZeroHilbert k) :
    0 ≤ ⟪u, shiftedResolventOp hμ hM u⟫_ℝ := by
  unfold shiftedResolventOp
  exact (isCoercive_shiftedBilinearCLM (k := k) hμ hM).inner_formSolutionOperator_self_nonneg
    (embeddingH2ToH1 k) u

/-- Weak Lax–Milgram solvability for `shiftedBilinearForm k μ Ξ M` on `H2ZeroSlab`. -/
theorem exists_shiftedBilinearForm_sol {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) (ℓ : H2ZeroHilbert →L[ℝ] ℝ) :
    ∃ u : H2ZeroSlab, ∀ θ : H2ZeroSlab, shiftedBilinearForm k μ Ξ M u θ = ℓ ⟨θ⟩ :=
  ⟨((isCoercive_shiftedBilinearCLM (k := k) hμ hM).formSolutionMap ℓ 1).toSlab, fun θ ↦ by
    have h := (isCoercive_shiftedBilinearCLM (k := k) hμ hM).apply_formSolutionMap ℓ 1 ⟨θ⟩
    rw [shiftedBilinearCLM_apply] at h
    exact h.trans (by simp [RCLike.inner_apply, mul_one])⟩

end Papers.arxiv_2512_23946
