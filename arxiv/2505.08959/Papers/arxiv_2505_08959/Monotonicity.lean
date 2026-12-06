module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonello Tamburrino, Antonio Corbo
   Esposito, Gianpaolo Piscitelli, "Monotonicity of the Laplace transform for tomography in
   dissipative systems", arXiv:2505.08959, https://arxiv.org/abs/2505.08959, DOI:
   https://doi.org/10.1088/1361-6420/ae4823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08959.EddyCurrentModes
public import Papers.arxiv_2505_08959.FunctionSpaces
public import Papers.arxiv_2505_08959.TransferExistence

/-!
# Loewner Monotonicity of the MQS Transfer Operator

Quadratic-form monotonicity of the compressed resistivity operator on $H_L(\Omega_C)$, general
Loewner-order properties for bounded Hilbert-space operators (translation invariance, adjoint
congruence, and coercive self-adjoint inversion), spectral antitonicity of the principal eddy
relaxation constant $\tau_1(\eta)$ and pole threshold $\lambda_1(\eta) = -1 / \tau_1(\eta)$, and
the Loewner antitonicity principle for the magneto-quasi-static transfer operator
$\mathcal{H}_\eta(\lambda)$ together with concrete 3D coaxial-ball counterexamples and strict
discrimination witnesses under standard Lean axioms.

## Main declarations

- `inner_projResistivityOp_self_eq_setIntegral`, `inner_projResistivityOp_le_of_ae_le`,
  `projResistivityOp_le_iff_forall_inner_le`.
- `loewner_add_right_iff`, `loewner_adjoint_conj`, `inner_symm_sub_inner_symm`,
  `symm_le_symm_of_coercive`, `le_iff_symm_le_symm_of_coercive`,
  `inner_symm_lt_inner_symm_of_coercive_sub`, `not_genProp_a_literal_HL_ball`,
  `not_genProp_a_indefinite_HL_ball`.
- `tau1_antitone`, `poleThreshold_antitone`, `max_poleThreshold_eq_left`.
- `forwardImpedanceOp_le_iff`, `forwardImpedanceEquiv_symm_le_iff`,
  `not_transferOp_monotone_coaxial_balls`, `transferOp_antitone`, `transferOp_neg_inv_antitone`,
  `not_ae_le_of_not_transferOp_le`, `inner_transferOp_lt_of_uniform_gap`,
  `exists_coaxial_balls_transferOp_strict_antitone`.

## Source correspondence

- `\label{lem:MonoEta}` and Equations (650)–(654) (`Main_02.tex`, Section 4):
  `inner_projResistivityOp_self_eq_setIntegral`, `inner_projResistivityOp_le_of_ae_le`,
  `projResistivityOp_le_iff_forall_inner_le`, `projResistivityOp_mono`.
- `\label{lm:GenProp}` (`Main_02.tex`, Section 4): `loewner_add_right_iff`,
  `loewner_adjoint_conj`, `inner_symm_sub_inner_symm`, `symm_le_symm_of_coercive`,
  `le_iff_symm_le_symm_of_coercive`, `inner_symm_lt_inner_symm_of_coercive_sub`,
  `not_genProp_a_literal_HL_ball`, `not_genProp_a_indefinite_HL_ball`.
- `\label{monotrans}`, and
  the $-\tau^{-1}$ parametrization (`Main_02.tex`, Sections 1, 4, 6): `tau1_antitone`,
  `poleThreshold_antitone`, `forwardImpedanceOp_le_iff`, `forwardImpedanceEquiv_symm_le_iff`,
  `not_transferOp_monotone_coaxial_balls`, `transferOp_antitone`, `transferOp_neg_inv_antitone`,
  `not_ae_le_of_not_transferOp_le`, `exists_coaxial_balls_transferOp_strict_antitone`.

## Formalization Notes

1. In `arXiv:2505.08959` (`Main_02.tex`, Section 4, `\label{lm:GenProp}`(a), line 662), the
   characterization $\mathcal{A}_1 \preceq \mathcal{A}_2 \iff \mathcal{A}_2^{-1} \succeq
   \mathcal{A}_1^{-1}$ is stated for arbitrary invertible symmetric operators $\mathcal{A}_1,
   \mathcal{A}_2$. Operator inversion reverses the Loewner order ($\mathcal{A}_2^{-1} \preceq
   \mathcal{A}_1^{-1}$) and additionally requires positivity/coercivity: on $H_L(B(0, 1))$,
   $\mathrm{id} \preceq 2\,\mathrm{id}$ refutes the unreversed inequality
   (`not_genProp_a_literal_HL_ball`), while $-\mathrm{id} \preceq \mathrm{id}$ refutes even the
   reversed inequality when coercivity is omitted (`not_genProp_a_indefinite_HL_ball`). Under
   coercivity of $\mathcal{A}_1$ and $\mathcal{A}_2$, the sharp equivalence
   $\mathcal{A}_1 \preceq \mathcal{A}_2 \iff \mathcal{A}_2^{-1} \preceq \mathcal{A}_1^{-1}$ holds
   (`le_iff_symm_le_symm_of_coercive`).
2. In `arXiv:2505.08959` (`Main_02.tex`, `\label{eq:Monotonicity_intro}` at line 162,
   `\label{monotrans}` / `\label{eq:Monotonicity}` at lines 674–680, and
   `\label{eq:Monotonicity_conclusion}` at line 809), the transfer operator is stated to satisfy
   the isotone implication $\alpha \le \beta \implies \mathcal{H}_\alpha(\lambda) \preceq
   \mathcal{H}_\beta(\lambda)$. In the proof (`\label{eq:MonoInt}`, line 688), the inverted
   impedance inequality $Z_\beta(\lambda)^{-1} \preceq Z_\alpha(\lambda)^{-1}$ holds for
   $\lambda > \max\{\lambda_1(\alpha), \lambda_1(\beta)\}$, so congruence by
   $\mathcal{B} = -\lambda \mathcal{P}_C \mathcal{A}_{cs}$ yields the reversed (antitone) Loewner
   relation $\mathcal{H}_\beta(\lambda) \preceq \mathcal{H}_\alpha(\lambda)$
   (`transferOp_antitone`), with contrapositive $\mathcal{H}_\beta(\lambda) \not\preceq
   \mathcal{H}_\alpha(\lambda) \implies \alpha \not\le \beta$ corresponding to `\label{eq:MIP}`
   (`not_ae_le_of_not_transferOp_le`). On disjoint coaxial 3D balls $\Omega_C = B(0, 1)$ and
   $\Omega_S = B((0, 0, 3), 1)$ with $\mu_0 = 1$, $\alpha \equiv 1 \le 2 \equiv \beta$, and
   $\lambda = 1$, the isotone relation fails (`not_transferOp_monotone_coaxial_balls`) and strict
   antitonicity $\mathcal{H}_\beta(1) \prec \mathcal{H}_\alpha(1)$ holds
   (`exists_coaxial_balls_transferOp_strict_antitone`).
-/

public section
noncomputable section

namespace Papers.arxiv_2505_08959

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProduct NNReal RealInnerProductSpace Topology

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Monotonicity of the Compressed Resistivity Operator -/

/-- Integral representation of the quadratic form $\langle w, \mathcal{P}_C \eta \mathcal{P}_C w
\rangle = \int_{\Omega_C} \eta(x)\,\|w(x)\|^2\,dx$ on $H_L(\Omega_C)$. -/
theorem inner_projResistivityOp_self_eq_setIntegral
    (ΩC : Opens (EuclideanSpace ℝ (Fin 3))) (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (w : HL ΩC) :
    ⟪w, projResistivityOp ΩC η hη w⟫_ℝ =
      ∫ x in SetLike.coe ΩC, η x * ‖(inclHL ΩC w) x‖ ^ 2 := by
  rw [real_inner_comm, inner_projResistivityOp_eq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq])

/-- Pointwise almost-everywhere order $\alpha \le \beta$ on $\Omega_C$ implies quadratic-form
monotonicity of `projResistivityOp` on $H_L(\Omega_C)$. -/
theorem inner_projResistivityOp_le_of_ae_le {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hαβ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), α x ≤ β x) (w : HL ΩC) :
    ⟪w, projResistivityOp ΩC α hα w⟫_ℝ ≤ ⟪w, projResistivityOp ΩC β hβ w⟫_ℝ := by
  refine sub_nonneg.mp ?_; rw [← inner_sub_right, ← sub_apply]
  exact (projResistivityOp_mono hα hβ hαβ).inner_nonneg_right w

private lemma le_iff_forall_inner_le_of_isSelfAdjoint {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {A B : X →L[ℝ] X}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ w : X, ⟪w, A w⟫_ℝ ≤ ⟪w, B w⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨fun h w ↦ sub_nonneg.mp ?_, fun h ↦ ⟨hB.sub hA, fun w ↦ ?_⟩⟩
  · rw [← inner_sub_right, ← sub_apply, real_inner_comm]; exact h.2 w
  · rw [sub_apply, inner_sub_left, real_inner_comm w (B w), real_inner_comm w (A w)]
    exact sub_nonneg.mpr (h w)

/-- Characterization of the Loewner order between compressed resistivity operators on
$H_L(\Omega_C)$ by pointwise quadratic-form inequalities. -/
theorem projResistivityOp_le_iff_forall_inner_le {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe ΩC))) :
    projResistivityOp ΩC α hα ≤ projResistivityOp ΩC β hβ ↔
      ∀ w : HL ΩC, ⟪w, projResistivityOp ΩC α hα w⟫_ℝ ≤ ⟪w, projResistivityOp ΩC β hβ w⟫_ℝ :=
  le_iff_forall_inner_le_of_isSelfAdjoint
    (isSelfAdjoint_projResistivityOp ΩC α hα) (isSelfAdjoint_projResistivityOp ΩC β hβ)

/-! ### Section 2: General Loewner Order Properties, Coercive Inversion, and Counterexamples -/

section GeneralLoewner
private lemma le_iff_of_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A₁ A₂ B₁ B₂ : X →L[ℝ] X} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂) : (A₁ ≤ A₂) ↔ (B₁ ≤ B₂) := by
  subst h₁ h₂; rfl
private lemma le_of_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A₁ A₂ B₁ B₂ : X →L[ℝ] X} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂) (hB : B₁ ≤ B₂) : A₁ ≤ A₂ :=
  (le_iff_of_eq h₁ h₂).mpr hB
private lemma isPositive_of_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : X →L[ℝ] X} (h : A = B) (hB : B.IsPositive) : A.IsPositive := by subst h; exact hB
private lemma isSelfAdjoint_of_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {A B : X →L[ℝ] X} (h : A = B) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint A := by subst h; exact hB
private lemma not_le_of_inner_lt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : X →L[ℝ] X} {u : X} (hlt : ⟪B u, u⟫_ℝ < ⟪A u, u⟫_ℝ) : ¬ (A ≤ B) := fun hle ↦ by
  have hge := (ContinuousLinearMap.le_def.mp hle).inner_nonneg_left u
  rw [sub_apply, inner_sub_left] at hge; linarith
private lemma coe_sub_coe_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e₁ e₂ : X ≃L[ℝ] X) (u : X) : ((e₂ : X →L[ℝ] X) - (e₁ : X →L[ℝ] X)) u = e₂ u - e₁ u := rfl
private lemma sub_clm_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A B : X →L[ℝ] X) (u : X) : (A - B) u = A u - B u := rfl

/-- Translation invariance of the Loewner partial order on bounded operators on a real inner
product space: $A_1 \le A_2 \iff A_1 + C \le A_2 + C$. -/
theorem loewner_add_right_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A₁ A₂ C : X →L[ℝ] X) : A₁ ≤ A₂ ↔ A₁ + C ≤ A₂ + C :=
  (add_le_add_iff_right C).symm

/-- Adjoint congruence monotonicity for the Loewner order between real Hilbert spaces:
$A_1 \le A_2 \implies B^\dagger A_1 B \le B^\dagger A_2 B$. -/
theorem loewner_adjoint_conj {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A₁ A₂ : X →L[ℝ] X} (B : Y →L[ℝ] X) (hA : A₁ ≤ A₂) :
    B† ∘L A₁ ∘L B ≤ B† ∘L A₂ ∘L B := by
  rw [ContinuousLinearMap.le_def] at hA ⊢
  exact isPositive_of_eq (by ext y; simp) (hA.adjoint_conj B)

section HilbertEquivInversion
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma inner_selfAdjoint_eq {T : X →L[ℝ] X} (hT : IsSelfAdjoint T) (u v : X) :
    ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
  simpa only [ContinuousLinearMap.coe_coe] using hT.isSymmetric u v
private lemma isSelfAdjoint_symm {e : X ≃L[ℝ] X} (he : IsSelfAdjoint (e : X →L[ℝ] X)) :
    IsSelfAdjoint (e.symm : X →L[ℝ] X) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪e.symm u, v⟫_ℝ = ⟪u, e.symm v⟫_ℝ
  conv_lhs => rw [← e.apply_symm_apply v]
  conv_rhs => rw [← e.apply_symm_apply u]
  exact (inner_selfAdjoint_eq he (e.symm u) (e.symm v)).symm

omit [CompleteSpace X] in
private lemma coercive_symm_of_coercive {e : X ≃L[ℝ] X}
    (hc : ∃ c > 0, ∀ u : X, c * ‖u‖ ^ 2 ≤ ⟪e u, u⟫_ℝ) :
    ∃ c' > 0, ∀ w : X, c' * ‖w‖ ^ 2 ≤ ⟪e.symm w, w⟫_ℝ := by
  obtain ⟨c, hc_pos, hc_le⟩ := hc; let M : ℝ := ‖(e : X →L[ℝ] X)‖ + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM2_ne : M ^ 2 ≠ 0 := (sq_pos_of_pos hM_pos).ne'
  refine ⟨c / M ^ 2, div_pos hc_pos (sq_pos_of_pos hM_pos), fun w ↦ ?_⟩
  have hnorm : ‖w‖ ≤ M * ‖e.symm w‖ := calc
    ‖w‖ = ‖(e : X →L[ℝ] X) (e.symm w)‖ := by
      rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
    _ ≤ ‖(e : X →L[ℝ] X)‖ * ‖e.symm w‖ := le_opNorm _ _
    _ ≤ M * ‖e.symm w‖ := by dsimp only [M]; nlinarith [norm_nonneg (e.symm w)]
  have hsq : ‖w‖ ^ 2 ≤ M ^ 2 * ‖e.symm w‖ ^ 2 := by
    nlinarith [norm_nonneg w, mul_nonneg hM_pos.le (norm_nonneg (e.symm w))]
  calc (c / M ^ 2) * ‖w‖ ^ 2
      ≤ (c / M ^ 2) * (M ^ 2 * ‖e.symm w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hc_pos.le (sq_nonneg M))
    _ = c * ((M ^ 2)⁻¹ * M ^ 2) * ‖e.symm w‖ ^ 2 := by ring
    _ = c * ‖e.symm w‖ ^ 2 := by rw [inv_mul_cancel₀ hM2_ne, mul_one]
    _ ≤ ⟪e (e.symm w), e.symm w⟫_ℝ := hc_le (e.symm w)
    _ = ⟪e.symm w, w⟫_ℝ := by rw [e.apply_symm_apply, real_inner_comm]

/-- Exact quadratic resolvent difference identity for continuous linear equivalences on a real
Hilbert space when $e_1$ is self-adjoint:
$\langle e_1^{-1} w, w \rangle - \langle e_2^{-1} w, w \rangle =
\langle e_1(e_1^{-1} w - e_2^{-1} w), e_1^{-1} w - e_2^{-1} w \rangle +
\langle (e_2 - e_1)(e_2^{-1} w), e_2^{-1} w \rangle$. -/
theorem inner_symm_sub_inner_symm {e₁ e₂ : X ≃L[ℝ] X}
    (he₁ : IsSelfAdjoint (e₁ : X →L[ℝ] X)) (w : X) :
    ⟪e₁.symm w, w⟫_ℝ - ⟪e₂.symm w, w⟫_ℝ =
      ⟪e₁ (e₁.symm w - e₂.symm w), e₁.symm w - e₂.symm w⟫_ℝ +
        ⟪((e₂ : X →L[ℝ] X) - (e₁ : X →L[ℝ] X)) (e₂.symm w), e₂.symm w⟫_ℝ := by
  set u₁ : X := e₁.symm w; set u₂ : X := e₂.symm w
  have hu₁ : e₁ u₁ = w := e₁.apply_symm_apply w
  have hu₂ : e₂ u₂ = w := e₂.apply_symm_apply w
  have hsym : ⟪e₁ u₂, u₁⟫_ℝ = ⟪u₂, w⟫_ℝ := by
    simpa only [ContinuousLinearEquiv.coe_coe, hu₁] using inner_selfAdjoint_eq he₁ u₂ u₁
  rw [ContinuousLinearEquiv.map_sub, sub_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_sub_left]
  simp only [ContinuousLinearEquiv.coe_coe, hu₁, hu₂, hsym, real_inner_comm w u₁,
    real_inner_comm w u₂]
  ring

/-- Coercive self-adjoint continuous linear equivalences reverse the Loewner order under
inversion: if $e_1$ is coercive and $e_1 \le e_2$, then $e_2^{-1} \le e_1^{-1}$. -/
theorem symm_le_symm_of_coercive {e₁ e₂ : X ≃L[ℝ] X}
    (he₁ : IsSelfAdjoint (e₁ : X →L[ℝ] X)) (he₂ : IsSelfAdjoint (e₂ : X →L[ℝ] X))
    (hc₁ : ∃ c₁ > 0, ∀ u : X, c₁ * ‖u‖ ^ 2 ≤ ⟪e₁ u, u⟫_ℝ)
    (hle : (e₁ : X →L[ℝ] X) ≤ (e₂ : X →L[ℝ] X)) :
    (e₂.symm : X →L[ℝ] X) ≤ (e₁.symm : X →L[ℝ] X) := by
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := hc₁
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨(isSelfAdjoint_symm he₁).sub (isSelfAdjoint_symm he₂), fun w ↦ ?_⟩
  rw [sub_apply, inner_sub_left]; change 0 ≤ ⟪e₁.symm w, w⟫_ℝ - ⟪e₂.symm w, w⟫_ℝ
  rw [inner_symm_sub_inner_symm he₁ w]
  exact add_nonneg ((mul_nonneg hc₁_pos.le (sq_nonneg _)).trans (hc₁_le _))
    ((ContinuousLinearMap.le_def.mp hle).inner_nonneg_left (e₂.symm w))

/-- Equivalence between the Loewner order and the reversed inverse Loewner order for self-adjoint
coercive continuous linear equivalences on a real Hilbert space:
$e_1 \le e_2 \iff e_2^{-1} \le e_1^{-1}$. -/
theorem le_iff_symm_le_symm_of_coercive {e₁ e₂ : X ≃L[ℝ] X}
    (he₁ : IsSelfAdjoint (e₁ : X →L[ℝ] X)) (he₂ : IsSelfAdjoint (e₂ : X →L[ℝ] X))
    (hc₁ : ∃ c₁ > 0, ∀ u : X, c₁ * ‖u‖ ^ 2 ≤ ⟪e₁ u, u⟫_ℝ)
    (hc₂ : ∃ c₂ > 0, ∀ u : X, c₂ * ‖u‖ ^ 2 ≤ ⟪e₂ u, u⟫_ℝ) :
    (e₁ : X →L[ℝ] X) ≤ (e₂ : X →L[ℝ] X) ↔ (e₂.symm : X →L[ℝ] X) ≤ (e₁.symm : X →L[ℝ] X) :=
  ⟨symm_le_symm_of_coercive he₁ he₂ hc₁,
    symm_le_symm_of_coercive (isSelfAdjoint_symm he₂) (isSelfAdjoint_symm he₁)
      (coercive_symm_of_coercive hc₂)⟩

/-- Strict resolvent quadratic inequality when $e_1$ is self-adjoint and coercive and
$e_2 - e_1$ is coercive: for $w \ne 0$, $\langle e_2^{-1} w, w \rangle < \langle e_1^{-1} w, w
\rangle$. -/
theorem inner_symm_lt_inner_symm_of_coercive_sub {e₁ e₂ : X ≃L[ℝ] X}
    (he₁ : IsSelfAdjoint (e₁ : X →L[ℝ] X))
    (hc₁ : ∃ c₁ > 0, ∀ u : X, c₁ * ‖u‖ ^ 2 ≤ ⟪e₁ u, u⟫_ℝ)
    (hsub : ∃ δ > 0, ∀ u : X, δ * ‖u‖ ^ 2 ≤ ⟪((e₂ : X →L[ℝ] X) - (e₁ : X →L[ℝ] X)) u, u⟫_ℝ)
    {w : X} (hw : w ≠ 0) : ⟪e₂.symm w, w⟫_ℝ < ⟪e₁.symm w, w⟫_ℝ := by
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := hc₁; obtain ⟨δ, hδ_pos, hδ_le⟩ := hsub
  refine sub_pos.mp ?_; rw [inner_symm_sub_inner_symm he₁ w]
  have hu₂_ne : e₂.symm w ≠ 0 := (map_ne_zero_iff e₂.symm e₂.symm.injective).mpr hw
  exact add_pos_of_nonneg_of_pos ((mul_nonneg hc₁_pos.le (sq_nonneg _)).trans (hc₁_le _))
    ((mul_pos hδ_pos (sq_pos_of_pos (norm_pos_iff.mpr hu₂_ne))).trans_le (hδ_le (e₂.symm w)))
end HilbertEquivInversion

/-- Counterexample on $H_L(B(0, 1))$ refuting the unreversed inverse Loewner implication
$e_1 \le e_2 \implies e_1^{-1} \le e_2^{-1}$: the constant-resistivity equivalences $e_1$ for
$\eta \equiv 1$ and $e_2$ for $\eta \equiv 2$ are self-adjoint, coercive, and satisfy
$e_1 \le e_2$, whereas $\neg(e_1^{-1} \le e_2^{-1})$. -/
theorem not_genProp_a_literal_HL_ball :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let e₁ : HL ΩC ≃L[ℝ] HL ΩC :=
      projResistivityEquiv ΩC (fun _ ↦ 1) (isAdmissibleResistivity_const ΩC zero_lt_one)
    let e₂ : HL ΩC ≃L[ℝ] HL ΩC :=
      projResistivityEquiv ΩC (fun _ ↦ 2) (isAdmissibleResistivity_const ΩC zero_lt_two)
    IsSelfAdjoint (e₁ : HL ΩC →L[ℝ] HL ΩC) ∧ IsSelfAdjoint (e₂ : HL ΩC →L[ℝ] HL ΩC) ∧
      (∃ c₁ > 0, ∀ u : HL ΩC, c₁ * ‖u‖ ^ 2 ≤ ⟪e₁ u, u⟫_ℝ) ∧
      (∃ c₂ > 0, ∀ u : HL ΩC, c₂ * ‖u‖ ^ 2 ≤ ⟪e₂ u, u⟫_ℝ) ∧
      (e₁ : HL ΩC →L[ℝ] HL ΩC) ≤ (e₂ : HL ΩC →L[ℝ] HL ΩC) ∧
      ¬ ((e₁.symm : HL ΩC →L[ℝ] HL ΩC) ≤ (e₂.symm : HL ΩC →L[ℝ] HL ΩC)) := by
  intro ΩC e₁ e₂
  let h1 := isAdmissibleResistivity_const ΩC zero_lt_one
  let h2 := isAdmissibleResistivity_const ΩC zero_lt_two
  have hcoe₁ := coe_projResistivityEquiv ΩC (fun _ ↦ 1) h1
  have hcoe₂ := coe_projResistivityEquiv ΩC (fun _ ↦ 2) h2
  have hsa₁ := isSelfAdjoint_of_eq hcoe₁ (isSelfAdjoint_projResistivityOp ΩC _ _)
  have hc₁ : ∃ c₁ > 0, ∀ u : HL ΩC, c₁ * ‖u‖ ^ 2 ≤ ⟪e₁ u, u⟫_ℝ := ⟨1, zero_lt_one, fun u ↦ by
    rw [projResistivityEquiv_apply]
    exact le_inner_projResistivityOp_self h1.memLp (Filter.Eventually.of_forall fun _ ↦ le_rfl) u⟩
  have hc₂ : ∃ c₂ > 0, ∀ u : HL ΩC, c₂ * ‖u‖ ^ 2 ≤ ⟪e₂ u, u⟫_ℝ := ⟨2, zero_lt_two, fun u ↦ by
    rw [projResistivityEquiv_apply]
    exact le_inner_projResistivityOp_self h2.memLp (Filter.Eventually.of_forall fun _ ↦ le_rfl) u⟩
  refine ⟨hsa₁, isSelfAdjoint_of_eq hcoe₂ (isSelfAdjoint_projResistivityOp ΩC _ _), hc₁, hc₂,
    le_of_eq hcoe₁ hcoe₂ (projResistivityOp_mono h1.memLp h2.memLp
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)),
    not_le_of_inner_lt (u := toroidalHL ΩC 0 1 zero_lt_one Subset.rfl) ?_⟩
  refine inner_symm_lt_inner_symm_of_coercive_sub hsa₁ hc₁ ⟨1, zero_lt_one, fun u ↦ ?_⟩
    (toroidalHL_ne_zero ΩC 0 1 zero_lt_one Subset.rfl)
  have happ : ((e₂ : HL ΩC →L[ℝ] HL ΩC) - (e₁ : HL ΩC →L[ℝ] HL ΩC)) u =
      projResistivityOp ΩC ((fun _ ↦ 2) - (fun _ ↦ 1)) (h2.memLp.sub h1.memLp) u :=
    (coe_sub_coe_apply e₁ e₂ u).trans <|
      (congr_arg₂ (· - ·) (projResistivityEquiv_apply ΩC (fun _ ↦ 2) h2 u)
        (projResistivityEquiv_apply ΩC (fun _ ↦ 1) h1 u)).trans <|
      (sub_clm_apply _ _ u).symm.trans <| DFunLike.congr_fun
        (projResistivityOp_sub ΩC h2.memLp h1.memLp (h2.memLp.sub h1.memLp)).symm u
  exact (le_inner_projResistivityOp_self (h2.memLp.sub h1.memLp)
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; norm_num) u).trans_eq
    (congr_arg (⟪·, u⟫_ℝ) happ.symm)

/-- Counterexample on $H_L(B(0, 1))$ showing that coercivity cannot be dropped even for the
reversed inverse Loewner implication: $e_1 = -\mathrm{id}$ and $e_2 = \mathrm{id}$ are invertible
self-adjoint operators satisfying $e_1 \le e_2$, yet $\neg(e_2^{-1} \le e_1^{-1})$. -/
theorem not_genProp_a_indefinite_HL_ball :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let e₁ : HL ΩC ≃L[ℝ] HL ΩC := ContinuousLinearEquiv.neg ℝ
    let e₂ : HL ΩC ≃L[ℝ] HL ΩC := ContinuousLinearEquiv.refl ℝ (HL ΩC)
    IsSelfAdjoint (e₁ : HL ΩC →L[ℝ] HL ΩC) ∧ IsSelfAdjoint (e₂ : HL ΩC →L[ℝ] HL ΩC) ∧
      (e₁ : HL ΩC →L[ℝ] HL ΩC) ≤ (e₂ : HL ΩC →L[ℝ] HL ΩC) ∧
      ¬ ((e₂.symm : HL ΩC →L[ℝ] HL ΩC) ≤ (e₁.symm : HL ΩC →L[ℝ] HL ΩC)) := by
  intro ΩC e₁ e₂
  have hcoe₁ : (e₁ : HL ΩC →L[ℝ] HL ΩC) = -ContinuousLinearMap.id ℝ (HL ΩC) := by ext u; simp [e₁]
  have hcoe₂ : (e₂ : HL ΩC →L[ℝ] HL ΩC) = ContinuousLinearMap.id ℝ (HL ΩC) := rfl
  have hle₁₂ : -ContinuousLinearMap.id ℝ (HL ΩC) ≤ ContinuousLinearMap.id ℝ (HL ΩC) := by
    rw [ContinuousLinearMap.le_def, sub_neg_eq_add,
      ← two_smul ℝ (ContinuousLinearMap.id ℝ (HL ΩC))]
    exact isPositive_id.smul_of_nonneg zero_le_two
  let u₀ : HL ΩC := toroidalHL ΩC 0 1 zero_lt_one Subset.rfl
  have hu₀_pos : 0 < ‖u₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (toroidalHL_ne_zero ΩC 0 1 zero_lt_one Subset.rfl))
  refine ⟨isSelfAdjoint_of_eq hcoe₁ (IsSelfAdjoint.neg isPositive_id.isSelfAdjoint),
    isSelfAdjoint_of_eq hcoe₂ isPositive_id.isSelfAdjoint,
    le_of_eq hcoe₁ hcoe₂ hle₁₂, not_le_of_inner_lt (u := u₀) ?_⟩
  change ⟪-u₀, u₀⟫_ℝ < ⟪u₀, u₀⟫_ℝ; rw [inner_neg_left, real_inner_self_eq_norm_sq]; linarith
end GeneralLoewner

/-! ### Section 3: Spectral Antitonicity of $\tau_1(\eta)$ and $\lambda_1(\eta)$ -/

private lemma hl_eq_zero_of_not_nonempty {ΩC : Opens Vec3} (h : ¬ (SetLike.coe ΩC).Nonempty)
    (u : HL ΩC) : u = 0 := by
  have hsq : ‖u‖ ^ 2 = 0 := by
    rw [← norm_inclHL_apply ΩC u, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ False.elim (h ⟨x, hx⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Increasing the resistivity $\alpha \le \beta$ a.e. on $\Omega_C$ decreases (antitone) the
principal eddy-current relaxation time constant $\tau_1(\eta)$ whenever $\mu_0 \ge 0$. -/
theorem tau1_antitone {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β)
    (hαβ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), α x ≤ β x) :
    tau1 μ₀ ΩC hΩC β hβ ≤ tau1 μ₀ ΩC hΩC α hα := by
  rcases eq_or_lt_of_le hμ₀ with rfl | hμ₀_pos
  · simp [tau1_def, reducedEddyOp_def]
  · by_cases hΩC_ne : (SetLike.coe ΩC).Nonempty
    · obtain ⟨⟨j, hj_ne, hj_eq⟩, _⟩ := isGreatest_rayleigh_tau1 μ₀ ΩC hΩC hΩC_ne β hβ hμ₀_pos
      have hα_pos := inner_projResistivityOp_self_pos hα hj_ne
      have hle_eta : ⟪projResistivityOp ΩC α hα.memLp j, j⟫_ℝ ≤
          ⟪projResistivityOp ΩC β hβ.memLp j, j⟫_ℝ := by
        rw [real_inner_comm j (projResistivityOp ΩC α hα.memLp j),
          real_inner_comm j (projResistivityOp ΩC β hβ.memLp j)]
        exact inner_projResistivityOp_le_of_ae_le hα.memLp hβ.memLp hαβ j
      rw [hj_eq]
      exact (div_le_div_of_nonneg_left (inner_projAcc_self_nonneg hμ₀ ΩC hΩC j) hα_pos
        hle_eta).trans
        ((isGreatest_rayleigh_tau1 μ₀ ΩC hΩC hΩC_ne α hα hμ₀_pos).2 ⟨j, hj_ne, rfl⟩)
    · have hzero (η : Vec3 → ℝ) (hη : IsAdmissibleResistivity ΩC η) :
          reducedEddyOp μ₀ ΩC hΩC η hη = 0 :=
        ContinuousLinearMap.ext fun _ ↦ hl_eq_zero_of_not_nonempty hΩC_ne _
      simp [tau1_def, hzero α hα, hzero β hβ]

/-- Increasing the resistivity $\alpha \le \beta$ a.e. on nonempty $\Omega_C$ shifts the leading
pole threshold $\lambda_1(\eta) = -1 / \tau_1(\eta)$ to the left:
$\lambda_1(\beta) \le \lambda_1(\alpha)$. -/
theorem poleThreshold_antitone {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    {hΩC : Bornology.IsBounded (SetLike.coe ΩC)} (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β)
    (hαβ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), α x ≤ β x) :
    poleThreshold μ₀ ΩC hΩC β hβ ≤ poleThreshold μ₀ ΩC hΩC α hα := by
  rw [poleThreshold_def, poleThreshold_def, neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le (tau1_pos hμ₀ ΩC hΩC hΩC_ne β hβ)
    (tau1_antitone hμ₀.le hΩC hα hβ hαβ)

/-- Under $\alpha \le \beta$ a.e. on nonempty $\Omega_C$, the joint convergence threshold
$\max\{\lambda_1(\alpha), \lambda_1(\beta)\}$ simplifies to $\lambda_1(\alpha)$. -/
theorem max_poleThreshold_eq_left {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    {hΩC : Bornology.IsBounded (SetLike.coe ΩC)} (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β)
    (hαβ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), α x ≤ β x) :
    max (poleThreshold μ₀ ΩC hΩC α hα) (poleThreshold μ₀ ΩC hΩC β hβ) =
      poleThreshold μ₀ ΩC hΩC α hα :=
  max_eq_left (poleThreshold_antitone hμ₀ hΩC_ne hα hβ hαβ)

/-! ### Section 4: Antitonicity of the Transfer Operator and Coaxial-Ball Witnesses -/

/-- Loewner-order equivalence between compressed resistivity operators and forward MQS impedance
operators at fixed $\lambda \in \mathbb{R}$. -/
theorem forwardImpedanceOp_le_iff (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    projResistivityOp ΩC α hα ≤ projResistivityOp ΩC β hβ ↔
      forwardImpedanceOp μ₀ ΩC hΩC α hα lam ≤ forwardImpedanceOp μ₀ ΩC hΩC β hβ lam :=
  (loewner_add_right_iff (projResistivityOp ΩC α hα) (projResistivityOp ΩC β hβ)
    (lam • projAcc μ₀ ΩC hΩC)).trans
    (le_iff_of_eq (forwardImpedanceOp_def μ₀ ΩC hΩC α hα lam).symm
      (forwardImpedanceOp_def μ₀ ΩC hΩC β hβ lam).symm)

private lemma exists_coercive_forwardImpedanceEquiv {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC : Opens Vec3} {hΩC : Bornology.IsBounded (SetLike.coe ΩC)}
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {η : Vec3 → ℝ} (hη : IsAdmissibleResistivity ΩC η)
    {lam : ℝ} (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    ∃ c > 0, ∀ u : HL ΩC,
      c * ‖u‖ ^ 2 ≤ ⟪forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam u, u⟫_ℝ := by
  obtain ⟨c, hc_pos, hc_le⟩ := isCoercive_forwardBilinForm hμ₀ hΩC_ne hη hlam
  refine ⟨c, hc_pos, fun u ↦ ?_⟩; rw [forwardImpedanceEquiv_apply, real_inner_comm]
  simpa only [forwardBilinForm_apply, sq, mul_assoc] using hc_le u

/-- Reversed-inverse Loewner equivalence for `forwardImpedanceOp` above
$\max\{\lambda_1(\alpha), \lambda_1(\beta)\}$:
$Z_\alpha(\lambda) \le Z_\beta(\lambda) \iff Z_\beta(\lambda)^{-1} \le Z_\alpha(\lambda)^{-1}$. -/
theorem forwardImpedanceEquiv_symm_le_iff {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC : Opens (EuclideanSpace ℝ (Fin 3))} {hΩC : Bornology.IsBounded (SetLike.coe ΩC)}
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β) {lam : ℝ}
    (hlam : max (poleThreshold μ₀ ΩC hΩC α hα) (poleThreshold μ₀ ΩC hΩC β hβ) < lam) :
    forwardImpedanceOp μ₀ ΩC hΩC α hα.memLp lam ≤
        forwardImpedanceOp μ₀ ΩC hΩC β hβ.memLp lam ↔
      ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne β hβ hμ₀ lam (max_lt_iff.mp hlam).2).symm :
        HL ΩC →L[ℝ] HL ΩC) ≤
      ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne α hα hμ₀ lam (max_lt_iff.mp hlam).1).symm :
        HL ΩC →L[ℝ] HL ΩC) := by
  let hlamα := (max_lt_iff.mp hlam).1; let hlamβ := (max_lt_iff.mp hlam).2
  have hcoeα := coe_forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne α hα hμ₀ lam hlamα
  have hcoeβ := coe_forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne β hβ hμ₀ lam hlamβ
  exact (le_iff_of_eq hcoeα.symm hcoeβ.symm).trans (le_iff_symm_le_symm_of_coercive
    (isSelfAdjoint_of_eq hcoeα (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC α hα.memLp lam))
    (isSelfAdjoint_of_eq hcoeβ (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC β hβ.memLp lam))
    (exists_coercive_forwardImpedanceEquiv hμ₀ hΩC_ne hα hlamα)
    (exists_coercive_forwardImpedanceEquiv hμ₀ hΩC_ne hβ hlamβ))

/-- Sharp Loewner antitonicity of the MQS transfer operator: for $\alpha, \beta \in
L^\infty_+(\Omega_C)$ with $\alpha \le \beta$ a.e. on $\Omega_C$ and $\lambda >
\max\{\lambda_1(\alpha), \lambda_1(\beta)\}$, one has $\mathcal{H}_\beta(\lambda) \le
\mathcal{H}_\alpha(\lambda)$ on $H_L(\Omega_S)$. -/
theorem transferOp_antitone {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β) {lam : ℝ}
    (hlam : max (poleThreshold μ₀ ΩC hΩC α hα) (poleThreshold μ₀ ΩC hΩC β hβ) < lam)
    (hαβ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), α x ≤ β x) :
    transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne β hβ hμ₀ lam (max_lt_iff.mp hlam).2 ≤
      transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne α hα hμ₀ lam (max_lt_iff.mp hlam).1 := by
  have himp := (forwardImpedanceOp_le_iff μ₀ ΩC hΩC hα.memLp hβ.memLp lam).mp
    (projResistivityOp_mono hα.memLp hβ.memLp hαβ)
  exact le_of_eq
    (transferOp_eq_adjoint_conj μ₀ ΩC ΩS hΩC hΩS hΩC_ne β hβ hμ₀ lam (max_lt_iff.mp hlam).2)
    (transferOp_eq_adjoint_conj μ₀ ΩC ΩS hΩC hΩS hΩC_ne α hα hμ₀ lam (max_lt_iff.mp hlam).1)
    (loewner_adjoint_conj ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS)
      ((forwardImpedanceEquiv_symm_le_iff hμ₀ hΩC_ne hα hβ hlam).mp himp))

/-- Loewner antitonicity of $\eta \mapsto \mathcal{H}_\eta(-\tau^{-1})$ for $\tau < 0$ or
$\tau > \max\{\tau_1(\alpha), \tau_1(\beta)\}$. -/
theorem transferOp_neg_inv_antitone {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β) {τ : ℝ}
    (hτ : τ < 0 ∨ max (tau1 μ₀ ΩC hΩC α hα) (tau1 μ₀ ΩC hΩC β hβ) < τ)
    (hαβ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), α x ≤ β x) :
    transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne β hβ hμ₀ (-τ⁻¹)
        (poleThreshold_lt_neg_inv hμ₀ hΩC_ne hβ
          (hτ.imp_right (lt_of_le_of_lt (le_max_right _ _)))) ≤
      transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne α hα hμ₀ (-τ⁻¹)
        (poleThreshold_lt_neg_inv hμ₀ hΩC_ne hα
          (hτ.imp_right (lt_of_le_of_lt (le_max_left _ _)))) :=
  transferOp_antitone hμ₀ hΩC hΩS hΩC_ne hα hβ
    (max_lt (poleThreshold_lt_neg_inv hμ₀ hΩC_ne hα
      (hτ.imp_right (lt_of_le_of_lt (le_max_left _ _))))
      (poleThreshold_lt_neg_inv hμ₀ hΩC_ne hβ
        (hτ.imp_right (lt_of_le_of_lt (le_max_right _ _))))) hαβ

/-- Contrapositive monotonicity test for imaging: if $\mathcal{H}_\beta(\lambda) \not\le
\mathcal{H}_\alpha(\lambda)$ at some $\lambda > \max\{\lambda_1(\alpha), \lambda_1(\beta)\}$, then
$\alpha \le \beta$ cannot hold almost everywhere on $\Omega_C$. -/
theorem not_ae_le_of_not_transferOp_le {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β) {lam : ℝ}
    (hlam : max (poleThreshold μ₀ ΩC hΩC α hα) (poleThreshold μ₀ ΩC hΩC β hβ) < lam)
    (hnot : ¬ (transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne β hβ hμ₀ lam (max_lt_iff.mp hlam).2 ≤
      transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne α hα hμ₀ lam (max_lt_iff.mp hlam).1)) :
    ¬ (∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), α x ≤ β x) :=
  fun hαβ ↦ hnot (transferOp_antitone hμ₀ hΩC hΩS hΩC_ne hα hβ hlam hαβ)

/-- Strict quadratic-form decrease of `transferOp` when $\beta - \alpha \ge \delta > 0$ a.e. on
$\Omega_C$, $\lambda \ne 0$, and the coupled source field satisfies
$\mathcal{P}_C \mathcal{A}_{cs} j_S \ne 0$. -/
theorem inner_transferOp_lt_of_uniform_gap {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : IsAdmissibleResistivity ΩC α) (hβ : IsAdmissibleResistivity ΩC β) {lam : ℝ}
    (hlamα : poleThreshold μ₀ ΩC hΩC α hα < lam) (hlamβ : poleThreshold μ₀ ΩC hΩC β hβ < lam)
    (hlam_ne : lam ≠ 0) (hgap : ∃ δ > 0, ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), δ ≤ β x - α x)
    {jS : HL ΩS} (hjS : projAcs μ₀ ΩC ΩS hΩC hΩS jS ≠ 0) :
    ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne β hβ hμ₀ lam hlamβ jS, jS⟫_ℝ <
      ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne α hα hμ₀ lam hlamα jS, jS⟫_ℝ := by
  rw [inner_transferOp_eq_sq_mul, inner_transferOp_eq_sq_mul]
  refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_ne_zero hlam_ne)
  let eα := forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne α hα hμ₀ lam hlamα
  let eβ := forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne β hβ hμ₀ lam hlamβ
  obtain ⟨δ, hδ_pos, hδ_ae⟩ := hgap
  refine inner_symm_lt_inner_symm_of_coercive_sub
    (isSelfAdjoint_of_eq (coe_forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne α hα hμ₀ lam hlamα)
      (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC α hα.memLp lam))
    (exists_coercive_forwardImpedanceEquiv hμ₀ hΩC_ne hα hlamα) ⟨δ, hδ_pos, fun u ↦ ?_⟩ hjS
  have happ : ((eβ : HL ΩC →L[ℝ] HL ΩC) - (eα : HL ΩC →L[ℝ] HL ΩC)) u =
      projResistivityOp ΩC (β - α) (hβ.memLp.sub hα.memLp) u :=
    (coe_sub_coe_apply eα eβ u).trans <|
      (congr_arg₂ (· - ·) (forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne β hβ hμ₀ lam hlamβ u)
        (forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne α hα hμ₀ lam hlamα u)).trans <|
      (sub_clm_apply _ _ u).symm.trans <|
      DFunLike.congr_fun (forwardImpedanceOp_sub_left μ₀ ΩC hΩC hα.memLp hβ.memLp lam) u
  exact (le_inner_projResistivityOp_self (hβ.memLp.sub hα.memLp) hδ_ae u).trans_eq
    (congr_arg (⟪·, u⟫_ℝ) happ.symm)

private lemma disjoint_closure_coaxial_balls :
    Disjoint (closure (Metric.ball (0 : Vec3) 1))
      (closure (Metric.ball (WithLp.toLp 2 ![0, 0, 3] : Vec3) 1)) := by
  refine (Metric.closedBall_disjoint_closedBall ?_).mono
    closure_ball_subset_closedBall closure_ball_subset_closedBall
  have hdist : dist (0 : Vec3) (WithLp.toLp 2 ![0, 0, 3]) = 3 := by
    rw [dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]; simp
  linarith

/-- Concrete 3D counterexample on disjoint coaxial unit balls $\Omega_C = B(0, 1)$ and
$\Omega_S = B((0, 0, 3), 1)$ refuting the isotone inequality $\mathcal{H}_\alpha(\lambda) \le
\mathcal{H}_\beta(\lambda)$: for $\mu_0 = 1$, $\alpha \equiv 1 \le 2 \equiv \beta$, and
$\lambda = 1 > \max\{\lambda_1(\alpha), \lambda_1(\beta)\}$, a toroidal source mode satisfies
$\langle \mathcal{H}_\beta(1) j_S, j_S \rangle < \langle \mathcal{H}_\alpha(1) j_S, j_S \rangle$,
so $\neg(\mathcal{H}_\alpha(1) \le \mathcal{H}_\beta(1))$. -/
theorem not_transferOp_monotone_coaxial_balls :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    let hΩC_ne : (SetLike.coe ΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let α : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let β : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let hα : IsAdmissibleResistivity ΩC α := isAdmissibleResistivity_const ΩC zero_lt_one
    let hβ : IsAdmissibleResistivity ΩC β := isAdmissibleResistivity_const ΩC zero_lt_two
    let hlamα : poleThreshold 1 ΩC Metric.isBounded_ball α hα < 1 :=
      (poleThreshold_nonpos 1 ΩC Metric.isBounded_ball α hα).trans_lt zero_lt_one
    let hlamβ : poleThreshold 1 ΩC Metric.isBounded_ball β hβ < 1 :=
      (poleThreshold_nonpos 1 ΩC Metric.isBounded_ball β hβ).trans_lt zero_lt_one
    Disjoint (closure (SetLike.coe ΩC)) (closure (SetLike.coe ΩS)) ∧ (∀ x, α x ≤ β x) ∧
      (∃ jS : HL ΩS,
        ⟪transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne β hβ
            zero_lt_one 1 hlamβ jS, jS⟫_ℝ <
          ⟪transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne α hα
            zero_lt_one 1 hlamα jS, jS⟫_ℝ) ∧
      ¬ (transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne α hα
          zero_lt_one 1 hlamα ≤
        transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne β hβ
          zero_lt_one 1 hlamβ) := by
  intro ΩC ΩS hΩC_ne α β hα hβ hlamα hlamβ
  obtain ⟨jS, _, _, hjS_ne⟩ := exists_projAcs_ne_zero_coaxial_balls (μ₀ := 1) zero_lt_one
  have hlt := inner_transferOp_lt_of_uniform_gap zero_lt_one (ΩC := ΩC) (ΩS := ΩS)
    Metric.isBounded_ball Metric.isBounded_ball hΩC_ne hα hβ hlamα hlamβ one_ne_zero
    ⟨1, zero_lt_one, Filter.Eventually.of_forall fun _ ↦ by norm_num [α, β]⟩ hjS_ne
  exact ⟨disjoint_closure_coaxial_balls, fun _ ↦ by norm_num [α, β], ⟨jS, hlt⟩,
    not_le_of_inner_lt hlt⟩

/-- Intended-domain joint non-vacuity and strict Loewner discrimination on disjoint coaxial 3D
unit balls $\Omega_C = B(0, 1)$ and $\Omega_S = B((0, 0, 3), 1)$: for $\mu_0 = 1$,
$\alpha \equiv 1$, $\beta \equiv 2$, and $\lambda = 1 > \max\{\lambda_1(\alpha),
\lambda_1(\beta)\}$, the strict Loewner inequality $\mathcal{H}_\beta(1) < \mathcal{H}_\alpha(1)$
holds on $H_L(\Omega_S)$. -/
theorem exists_coaxial_balls_transferOp_strict_antitone :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    let hΩC_ne : (SetLike.coe ΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let α : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let β : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let hα : IsAdmissibleResistivity ΩC α := isAdmissibleResistivity_const ΩC zero_lt_one
    let hβ : IsAdmissibleResistivity ΩC β := isAdmissibleResistivity_const ΩC zero_lt_two
    let hlam : max (poleThreshold 1 ΩC Metric.isBounded_ball α hα)
        (poleThreshold 1 ΩC Metric.isBounded_ball β hβ) < 1 :=
      max_lt ((poleThreshold_nonpos 1 ΩC Metric.isBounded_ball α hα).trans_lt zero_lt_one)
        ((poleThreshold_nonpos 1 ΩC Metric.isBounded_ball β hβ).trans_lt zero_lt_one)
    Disjoint (closure (SetLike.coe ΩC)) (closure (SetLike.coe ΩS)) ∧
      transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne β hβ
          zero_lt_one 1 (max_lt_iff.mp hlam).2 <
        transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne α hα
          zero_lt_one 1 (max_lt_iff.mp hlam).1 := by
  intro ΩC ΩS hΩC_ne α β hα hβ hlam
  have hle := transferOp_antitone zero_lt_one (ΩC := ΩC) (ΩS := ΩS)
    Metric.isBounded_ball Metric.isBounded_ball hΩC_ne hα hβ hlam
    (Filter.Eventually.of_forall fun _ ↦ by norm_num [α, β])
  obtain ⟨hdisj, _, ⟨jS, hlt⟩, _⟩ := not_transferOp_monotone_coaxial_balls
  refine ⟨hdisj, lt_of_le_of_ne hle fun heq ↦ ?_⟩
  have heq_inner := congr_arg (fun T : HL ΩS →L[ℝ] HL ΩS ↦ ⟪T jS, jS⟫_ℝ) heq
  exact lt_irrefl _ (hlt.trans_eq heq_inner.symm)

end Papers.arxiv_2505_08959

end
