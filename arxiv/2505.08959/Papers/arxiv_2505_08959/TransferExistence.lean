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

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2505_08959.EddyCurrentModes
public import Papers.arxiv_2505_08959.FunctionSpaces

/-!
# Transfer Operator Coercivity, Lax-Milgram Invertibility, and Spectral Poles

Coercivity of the compressed resistivity bilinear form on $H_L(\Omega_C)$, the forward MQS
impedance operator $\mathcal{P}_C (\eta \mathcal{I} + \lambda \mathcal{A}_{cc}) \mathcal{P}_C$ and
its bounded bilinear form $\mathcal{S}$, sharp coercivity above
$\lambda_1(\eta) = -1/\tau_1(\eta)$, Lax-Milgram solvability and operator invertibility,
non-invertibility at all generalized eddy poles $-1 / \tau_n(\eta)$, and existence, uniqueness,
and Hilbert-space structure of $\mathcal{H}_\eta$ under standard Lean axioms.

## Main declarations

- `projResistivityBilinForm`, `isCoercive_projResistivityBilinForm`.
- `forwardImpedanceOp`, `forwardBilinForm`, `inner_forwardImpedanceOp_eq`,
  `one_add_min_zero_mul_tau1_pos`, `le_inner_forwardImpedanceOp_self`,
  `isCoercive_forwardBilinForm`, `isPositive_forwardImpedanceOp`,
  `inner_forwardImpedanceOp_self_pos`, `isCoercive_forwardBilinForm_iff`,
  `eLpNorm_top_toReal_pos_of_admissible`, `abs_forwardBilinForm_le`,
  `abs_forwardBilinForm_le_tau1_const`, `norm_forwardImpedanceOp_le`, `norm_forwardBilinForm_le`.
- `existsUnique_laxMilgram_forwardImpedanceOp`, `forwardImpedanceEquiv`,
  `isUnit_forwardImpedanceOp`, `norm_forwardImpedanceEquiv_symm_le`, `poleThreshold_lt_neg_inv`,
  `isUnit_forwardImpedanceOp_neg_inv`, `forwardImpedanceOp_eddyMode_pole`,
  `not_isUnit_forwardImpedanceOp_eddyTimeConst_pole`,
  `not_isUnit_forwardImpedanceOp_poleThreshold`.
- `transferOp`, `transferOp_eq_adjoint_conj`, `inner_transferOp_eq`, `inner_transferOp_eq_sq_mul`,
  `isSelfAdjoint_transferOp`, `isPositive_transferOp`, `existsUnique_transferOp`,
  `exists_inner_transferOp_self_pos_coaxial_balls`.

## Source correspondence

- `\label{prop:eta_pos}`, necessity remark, `\label{eq:bounded_sesq}` (`Main_02.tex`, Section 3.3):
  `projResistivityBilinForm`, `isCoercive_projResistivityBilinForm`, `forwardImpedanceOp`,
  `forwardBilinForm`, `le_inner_forwardImpedanceOp_self`, `isCoercive_forwardBilinForm`,
  `isCoercive_forwardBilinForm_iff`, `abs_forwardBilinForm_le`,
  `abs_forwardBilinForm_le_tau1_const`.
- `\label{thm:MainRes}`, and
  poles (`Main_02.tex`, Sections 3.1, 3.3, 4): `existsUnique_laxMilgram_forwardImpedanceOp`,
  `forwardImpedanceEquiv`, `isUnit_forwardImpedanceOp`, `isUnit_forwardImpedanceOp_neg_inv`,
  `forwardImpedanceOp_eddyMode_pole`, `not_isUnit_forwardImpedanceOp_poleThreshold`, `transferOp`,
  `transferOp_eq_adjoint_conj`, `existsUnique_transferOp`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_08959

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProduct NNReal RealInnerProductSpace Topology

section AbstractHilbertHelpers
variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private def rightInnerBilin (T : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ :=
  (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip).comp T).flip
private lemma rightInnerBilin_apply (T : H →L[ℝ] H) (v w : H) :
    rightInnerBilin T v w = ⟪v, T w⟫_ℝ := by rfl
private lemma inner_add_smul_right (v x y : H) (c : ℝ) :
    ⟪v, x + c • y⟫_ℝ = ⟪v, x⟫_ℝ + c * ⟪v, y⟫_ℝ := by rw [inner_add_right, real_inner_smul_right]
private lemma inner_self_add_smul_right (w x y : H) (c : ℝ) :
    ⟪w, x + c • y⟫_ℝ = ⟪x, w⟫_ℝ + c * ⟪y, w⟫_ℝ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_comm x w, real_inner_comm y w]
private lemma pos_of_isCoercive {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B) {u : H}
    (hu : u ≠ 0) : 0 < B u u := by
  rcases hB with ⟨C, hC_pos, hC⟩
  exact (mul_pos (mul_pos hC_pos (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hu)).trans_le (hC u)
private lemma inner_symm_pos_aux {T : H →L[ℝ] H} (e : H ≃L[ℝ] H) (he : ∀ u, e u = T u)
    (hpos : ∀ u, u ≠ 0 → 0 < ⟪u, T u⟫_ℝ) {w : H} (hw : w ≠ 0) : 0 < ⟪e.symm w, w⟫_ℝ := by
  have hu : e.symm w ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr hw
  calc 0 < ⟪e.symm w, T (e.symm w)⟫_ℝ := hpos (e.symm w) hu
    _ = ⟪e.symm w, w⟫_ℝ := by rw [← he, e.apply_symm_apply]
private lemma norm_symm_le_aux {T : H →L[ℝ] H} (e : H ≃L[ℝ] H) (he : ∀ u, e u = T u)
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, T u⟫_ℝ) :
    ‖(e.symm : H →L[ℝ] H)‖ ≤ c⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun w ↦ (le_inv_mul_iff₀ hc).mpr ?_
  change c * ‖e.symm w‖ ≤ ‖w‖
  by_cases hu : e.symm w = 0
  · rw [hu, norm_zero, mul_zero]; exact norm_nonneg w
  · refine (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp ?_
    calc c * ‖e.symm w‖ * ‖e.symm w‖ = c * ‖e.symm w‖ ^ 2 := by ring
      _ ≤ ⟪e.symm w, T (e.symm w)⟫_ℝ := hcoerc (e.symm w)
      _ = ⟪e.symm w, w⟫_ℝ := by rw [← he, e.apply_symm_apply]
      _ ≤ ‖w‖ * ‖e.symm w‖ := by rw [mul_comm]; exact real_inner_le_norm _ _
private lemma not_isUnit_of_apply_eq_zero {T : H →L[ℝ] H} {x : H} (hx : x ≠ 0) (hTx : T x = 0) :
    ¬ IsUnit T := by
  rintro ⟨u, hu⟩; have h0 : (u : H →L[ℝ] H) x = 0 := by rw [hu, hTx]
  exact hx (calc x = (↑u⁻¹ * ↑u : H →L[ℝ] H) x := by rw [Units.inv_mul]; rfl
    _ = (↑u⁻¹ : H →L[ℝ] H) ((u : H →L[ℝ] H) x) := rfl
    _ = 0 := by rw [h0, map_zero])
private lemma norm_sandwich_le (C : H →L[ℝ] H₂) (Z : H →L[ℝ] H) (A : H₂ →L[ℝ] H) (lam : ℝ) :
    ‖(lam • C) ∘L Z ∘L (lam • A)‖ ≤ lam ^ 2 * ‖C‖ * ‖Z‖ * ‖A‖ := by
  calc ‖(lam • C) ∘L Z ∘L (lam • A)‖ ≤ ‖lam • C‖ * ‖Z ∘L (lam • A)‖ := opNorm_comp_le _ _
    _ ≤ ‖lam • C‖ * (‖Z‖ * ‖lam • A‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = lam ^ 2 * ‖C‖ * ‖Z‖ * ‖A‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs]
        have hsq : |lam| * |lam| = lam ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
        linear_combination ‖C‖ * ‖Z‖ * ‖A‖ * hsq
private lemma sandwich_apply_of_eq {T : H →L[ℝ] H} (e : H ≃L[ℝ] H) (he : ∀ x, e x = T x)
    (C : H →L[ℝ] H₂) (A : H₂ →L[ℝ] H) (lam : ℝ) {jS : H₂} {j : H} (hj : T j = -lam • A jS) :
    ((lam • C) ∘L (e.symm : H →L[ℝ] H) ∘L (lam • A)) jS = -lam • C j := by
  have hsymm : e.symm (lam • A jS) = -j := e.injective <| by
    rw [e.apply_symm_apply, map_neg, he, hj, neg_smul, neg_neg]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply, hsymm, map_neg, neg_smul]
private lemma eq_sandwich_of_forall_eq {T : H →L[ℝ] H} (e : H ≃L[ℝ] H) (he : ∀ x, e x = T x)
    (C : H →L[ℝ] H₂) (A : H₂ →L[ℝ] H) (lam : ℝ) {M : H₂ →L[ℝ] H₂}
    (hM : ∀ (jS : H₂) (j : H), T j = -lam • A jS → M jS = -lam • C j) :
    M = (lam • C) ∘L (e.symm : H →L[ℝ] H) ∘L (lam • A) := by
  ext jS; have hj : T (e.symm (-lam • A jS)) = -lam • A jS := by rw [← he, e.apply_symm_apply]
  rw [hM jS _ hj, sandwich_apply_of_eq e he C A lam hj]

section CompleteHelpers
variable [CompleteSpace H] [CompleteSpace H₂]
private lemma inner_selfAdjoint_apply {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (u v : H) :
    ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
  simpa only [ContinuousLinearMap.coe_coe] using hT.isSymmetric u v
private lemma laxMilgramEquiv_apply_eq {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hcoerc : IsCoercive (rightInnerBilin T)) (u : H) :
    hcoerc.continuousLinearEquivOfBilin u = T u :=
  ext_inner_right ℝ fun w ↦ by
    rw [hcoerc.continuousLinearEquivOfBilin_apply, rightInnerBilin_apply,
      inner_selfAdjoint_apply hT u w]
private lemma existsUnique_laxMilgram_aux {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hcoerc : IsCoercive (rightInnerBilin T)) (c : ℝ) (wc : H) :
    ∃! v : H, ∀ wc' : H, ⟪wc', T v⟫_ℝ = c * ⟪wc', wc⟫_ℝ := by
  let e := hcoerc.continuousLinearEquivOfBilin
  refine ⟨e.symm (c • wc), fun wc' ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← laxMilgramEquiv_apply_eq hT hcoerc, e.apply_symm_apply, real_inner_smul_right]
  · have hlm : ∀ wc' : H, ⟪c • wc, wc'⟫_ℝ = rightInnerBilin T v wc' := fun wc' ↦ by
      have hv' : ⟪wc', T v⟫_ℝ = c * ⟪wc', wc⟫_ℝ := hv wc'
      rw [real_inner_smul_left, real_inner_comm wc' wc, ← hv', rightInnerBilin_apply,
        ← inner_selfAdjoint_apply hT v wc', real_inner_comm]
    exact e.injective ((hcoerc.unique_continuousLinearEquivOfBilin hlm).symm.trans
      (e.apply_symm_apply (c • wc)).symm)
private lemma isSelfAdjoint_symm_aux {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (e : H ≃L[ℝ] H) (he : ∀ u, e u = T u) : IsSelfAdjoint (e.symm : H →L[ℝ] H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪e.symm u, v⟫_ℝ = ⟪u, e.symm v⟫_ℝ
  conv_lhs => rw [← e.apply_symm_apply v, he]
  conv_rhs => rw [← e.apply_symm_apply u, he]
  exact (inner_selfAdjoint_apply hT (e.symm u) (e.symm v)).symm
private lemma sandwich_eq_adjoint_conj {A : H₂ →L[ℝ] H} {C : H →L[ℝ] H₂} (hC : A† = C)
    (Z : H →L[ℝ] H) (lam : ℝ) :
    (lam • C) ∘L Z ∘L (lam • A) = ((-lam) • A)† ∘L Z ∘L ((-lam) • A) := by
  ext u; rw [map_smulₛₗ, starRingEnd_apply, star_trivial, hC]
  simp only [comp_apply, smul_apply, map_smul, smul_smul, neg_mul_neg]
private lemma inner_sandwich_eq {A : H₂ →L[ℝ] H} {C : H →L[ℝ] H₂} (hC : A† = C)
    (Z : H →L[ℝ] H) (lam : ℝ) (u v : H₂) :
    ⟪((lam • C) ∘L Z ∘L (lam • A)) u, v⟫_ℝ = ⟪Z ((-lam) • A u), (-lam) • A v⟫_ℝ := by
  rw [sandwich_eq_adjoint_conj hC Z lam, comp_apply, comp_apply, adjoint_inner_left]; rfl
private lemma inner_sandwich_eq_sq_mul {A : H₂ →L[ℝ] H} {C : H →L[ℝ] H₂} (hC : A† = C)
    (Z : H →L[ℝ] H) (lam : ℝ) (u v : H₂) :
    ⟪((lam • C) ∘L Z ∘L (lam • A)) u, v⟫_ℝ = lam ^ 2 * ⟪Z (A u), A v⟫_ℝ := by
  rw [inner_sandwich_eq hC Z lam u v, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
end CompleteHelpers
end AbstractHilbertHelpers

/-! ### Section 1: Coercivity of the Compressed Resistivity Bilinear Form -/

/-- Bounded bilinear form $(v, w) \mapsto \langle v, \mathcal{P}_C \eta \mathcal{P}_C w \rangle$
on $H_L(\Omega_C)$ associated with $\eta \in L^\infty(\Omega_C)$. -/
def projResistivityBilinForm (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) : HL ΩC →L[ℝ] HL ΩC →L[ℝ] ℝ :=
  rightInnerBilin (projResistivityOp ΩC η hη)
theorem projResistivityBilinForm_def (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) :
    projResistivityBilinForm ΩC η hη = (((innerSL ℝ : HL ΩC →L[ℝ] HL ΩC →L[ℝ] ℝ).flip).comp
      (projResistivityOp ΩC η hη)).flip := by rfl
@[simp, grind =] theorem projResistivityBilinForm_apply (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC)))
    (v w : HL ΩC) :
    projResistivityBilinForm ΩC η hη v w = ⟪v, projResistivityOp ΩC η hη w⟫_ℝ := by rfl
/-- Coercivity of `projResistivityBilinForm` on $H_L(\Omega_C)$ for $\eta \in L^\infty_+$. -/
theorem isCoercive_projResistivityBilinForm {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : IsAdmissibleResistivity ΩC η) :
    IsCoercive (projResistivityBilinForm ΩC η hη.memLp) := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  refine ⟨η₀, hη₀_pos, fun w ↦ ?_⟩
  rw [projResistivityBilinForm_apply, real_inner_comm, mul_assoc, ← sq]
  exact le_inner_projResistivityOp_self hη.memLp hη₀_ae w

/-! ### Section 2: Forward Impedance Operator, Bilinear Form, Coercivity, and Boundedness -/

section ForwardImpedance
variable (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC))
/-- Forward MQS impedance operator
$\mathcal{P}_C (\eta \mathcal{I} + \lambda \mathcal{A}_{cc}) \mathcal{P}_C$ on $H_L(\Omega_C)$. -/
def forwardImpedanceOp (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) : HL ΩC →L[ℝ] HL ΩC :=
  projResistivityOp ΩC η hη + lam • projAcc μ₀ ΩC hΩC
theorem forwardImpedanceOp_def (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    forwardImpedanceOp μ₀ ΩC hΩC η hη lam =
      projResistivityOp ΩC η hη + lam • projAcc μ₀ ΩC hΩC := by rfl
@[simp, grind =] theorem forwardImpedanceOp_apply (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) (w : HL ΩC) :
    forwardImpedanceOp μ₀ ΩC hΩC η hη lam w =
      projResistivityOp ΩC η hη w + lam • projAcc μ₀ ΩC hΩC w := by rfl
/-- At $\lambda = 0$, `forwardImpedanceOp` reduces to `projResistivityOp`. -/
@[simp] theorem forwardImpedanceOp_zero_right (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) :
    forwardImpedanceOp μ₀ ΩC hΩC η hη 0 = projResistivityOp ΩC η hη :=
  ContinuousLinearMap.ext fun w ↦ by rw [forwardImpedanceOp_apply, zero_smul, add_zero]
/-- Subtracting two forward impedance operators at equal $\lambda$ cancels the inductance term. -/
theorem forwardImpedanceOp_sub_left {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    forwardImpedanceOp μ₀ ΩC hΩC β hβ lam - forwardImpedanceOp μ₀ ΩC hΩC α hα lam =
      projResistivityOp ΩC (β - α) (hβ.sub hα) :=
  (ContinuousLinearMap.ext fun w ↦
    add_sub_add_right_eq_sub (projResistivityOp ΩC β hβ w) (projResistivityOp ΩC α hα w)
      (lam • projAcc μ₀ ΩC hΩC w)).trans (projResistivityOp_sub ΩC hβ hα (hβ.sub hα)).symm
/-- `forwardImpedanceOp` is self-adjoint on $H_L(\Omega_C)$. -/
theorem isSelfAdjoint_forwardImpedanceOp (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    IsSelfAdjoint (forwardImpedanceOp μ₀ ΩC hΩC η hη lam) := by
  rw [forwardImpedanceOp_def]
  exact (isSelfAdjoint_projResistivityOp ΩC η hη).add
    ((IsSelfAdjoint.all lam).smul (isSelfAdjoint_projAcc μ₀ ΩC hΩC))
@[simp] theorem adjoint_forwardImpedanceOp (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    (forwardImpedanceOp μ₀ ΩC hΩC η hη lam)† = forwardImpedanceOp μ₀ ΩC hΩC η hη lam :=
  (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC η hη lam).adjoint_eq
/-- Ambient $L^2(\Omega_C)$ pairing representation of `forwardImpedanceOp`. -/
theorem inner_forwardImpedanceOp_eq (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) (v w : HL ΩC) :
    ⟪v, forwardImpedanceOp μ₀ ΩC hΩC η hη lam w⟫_ℝ =
      ⟪inclHL ΩC v, mulResistivity ΩC η hη (inclHL ΩC w) + lam • Acc μ₀ ΩC hΩC w⟫_ℝ :=
  (inner_add_smul_right v (projResistivityOp ΩC η hη w) (projAcc μ₀ ΩC hΩC w) lam).trans <|
    (congr_arg₂ (· + ·)
      ((congr_arg (fun x ↦ ⟪v, x⟫_ℝ) (projResistivityOp_apply ΩC η hη w)).trans
        (inner_projHL_right ΩC v (mulResistivity ΩC η hη (inclHL ΩC w))))
      (congr_arg (lam * ·) (inner_right_projAcc_eq_inner_Acc μ₀ ΩC hΩC v w))).trans
      (inner_add_smul_right (inclHL ΩC v) (mulResistivity ΩC η hη (inclHL ΩC w))
        (Acc μ₀ ΩC hΩC w) lam).symm
/-- Bounded bilinear form $\mathcal{S}(v, w) = \langle v, \mathcal{P}_C (\eta \mathcal{I} +
\lambda \mathcal{A}_{cc}) \mathcal{P}_C w \rangle$ on $H_L(\Omega_C)$. -/
def forwardBilinForm (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) : HL ΩC →L[ℝ] HL ΩC →L[ℝ] ℝ :=
  rightInnerBilin (forwardImpedanceOp μ₀ ΩC hΩC η hη lam)
theorem forwardBilinForm_def (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    forwardBilinForm μ₀ ΩC hΩC η hη lam = (((innerSL ℝ : HL ΩC →L[ℝ] HL ΩC →L[ℝ] ℝ).flip).comp
      (forwardImpedanceOp μ₀ ΩC hΩC η hη lam)).flip := by rfl
@[simp, grind =] theorem forwardBilinForm_apply (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) (v w : HL ΩC) :
    forwardBilinForm μ₀ ΩC hΩC η hη lam v w = ⟪v, forwardImpedanceOp μ₀ ΩC hΩC η hη lam w⟫_ℝ := by
  rfl
/-- Symmetry of `forwardBilinForm` on $H_L(\Omega_C)$. -/
theorem forwardBilinForm_symm (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) (v w : HL ΩC) :
    forwardBilinForm μ₀ ΩC hΩC η hη lam v w = forwardBilinForm μ₀ ΩC hΩC η hη lam w v :=
  (inner_selfAdjoint_apply (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC η hη lam) v w).symm.trans
    (real_inner_comm w _)
/-- Explicit boundedness estimate for `forwardBilinForm` on $H_L(\Omega_C)$. -/
theorem abs_forwardBilinForm_le (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) (v w : HL ΩC) :
    |forwardBilinForm μ₀ ΩC hΩC η hη lam v w| ≤ ‖v‖ * ‖w‖ *
      ((eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal +
        |lam| * ‖projAcc μ₀ ΩC hΩC‖) := by
  have hsplit : forwardBilinForm μ₀ ΩC hΩC η hη lam v w =
      ⟪v, projResistivityOp ΩC η hη w⟫_ℝ + lam * ⟪v, projAcc μ₀ ΩC hΩC w⟫_ℝ :=
    inner_add_smul_right v (projResistivityOp ΩC η hη w) (projAcc μ₀ ΩC hΩC w) lam
  rw [hsplit]
  have h1 : |⟪v, projResistivityOp ΩC η hη w⟫_ℝ| ≤
      ‖v‖ * ((eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal * ‖w‖) :=
    (abs_real_inner_le_norm v _).trans <| mul_le_mul_of_nonneg_left
      ((le_opNorm (projResistivityOp ΩC η hη) w).trans (mul_le_mul_of_nonneg_right
        (norm_projResistivityOp_le ΩC η hη) (norm_nonneg w))) (norm_nonneg v)
  have h2 : |⟪v, projAcc μ₀ ΩC hΩC w⟫_ℝ| ≤ ‖v‖ * (‖projAcc μ₀ ΩC hΩC‖ * ‖w‖) :=
    (abs_real_inner_le_norm v _).trans <|
      mul_le_mul_of_nonneg_left (le_opNorm (projAcc μ₀ ΩC hΩC) w) (norm_nonneg v)
  calc |⟪v, projResistivityOp ΩC η hη w⟫_ℝ + lam * ⟪v, projAcc μ₀ ΩC hΩC w⟫_ℝ|
      ≤ |⟪v, projResistivityOp ΩC η hη w⟫_ℝ| + |lam| * |⟪v, projAcc μ₀ ΩC hΩC w⟫_ℝ| := by
        simpa only [abs_mul] using abs_add_le _ (lam * ⟪v, projAcc μ₀ ΩC hΩC w⟫_ℝ)
    _ ≤ ‖v‖ * ((eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal * ‖w‖) +
          |lam| * (‖v‖ * (‖projAcc μ₀ ΩC hΩC‖ * ‖w‖)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg lam))
    _ = ‖v‖ * ‖w‖ * ((eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal +
          |lam| * ‖projAcc μ₀ ΩC hΩC‖) := by ring
/-- Operator-norm upper bound for `forwardImpedanceOp`. -/
theorem norm_forwardImpedanceOp_le (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    ‖forwardImpedanceOp μ₀ ΩC hΩC η hη lam‖ ≤
      (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal + |lam| * ‖projAcc μ₀ ΩC hΩC‖ := by
  rw [forwardImpedanceOp_def]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]; gcongr; exact norm_projResistivityOp_le ΩC η hη
/-- Operator-norm upper bound for `forwardBilinForm`. -/
theorem norm_forwardBilinForm_le (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) :
    ‖forwardBilinForm μ₀ ΩC hΩC η hη lam‖ ≤
      (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal + |lam| * ‖projAcc μ₀ ΩC hΩC‖ := by
  have hM : 0 ≤ (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal +
      |lam| * ‖projAcc μ₀ ΩC hΩC‖ :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg lam) (norm_nonneg _))
  refine opNorm_le_bound _ hM fun v ↦
    opNorm_le_bound _ (mul_nonneg hM (norm_nonneg v)) fun w ↦ ?_
  rw [Real.norm_eq_abs]; exact (abs_forwardBilinForm_le μ₀ ΩC hΩC η hη lam v w).trans_eq (by ring)
end ForwardImpedance

section CoercivityAndSolvability
variable {μ₀ : ℝ} {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
  {hΩC : Bornology.IsBounded (SetLike.coe ΩC)} {η : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Strict positivity of $1 + \min(0, \lambda)\,\tau_1(\eta)$ when $\lambda > \lambda_1(\eta)$. -/
theorem one_add_min_zero_mul_tau1_pos (hμ₀ : 0 < μ₀) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    0 < 1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη := by
  have hτ₁ : 0 < tau1 μ₀ ΩC hΩC η hη := tau1_pos hμ₀ ΩC hΩC hΩC_ne η hη
  rcases le_or_gt 0 lam with h0 | hneg
  · rw [min_eq_left h0, zero_mul, add_zero]; exact zero_lt_one
  · rw [min_eq_right hneg.le]; rw [poleThreshold_def, div_lt_iff₀ hτ₁] at hlam; linarith
/-- Rayleigh quadratic lower bound for `forwardImpedanceOp` via `projResistivityOp` and `tau1`. -/
theorem le_inner_forwardImpedanceOp_self (hμ₀ : 0 ≤ μ₀) (hη : IsAdmissibleResistivity ΩC η)
    (lam : ℝ) (w : HL ΩC) :
    (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ ≤
      ⟪w, forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam w⟫_ℝ := by
  have hsplit := inner_self_add_smul_right w (projResistivityOp ΩC η hη.memLp w)
    (projAcc μ₀ ΩC hΩC w) lam
  refine (calc
    (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ
        = ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ + min 0 lam *
            (tau1 μ₀ ΩC hΩC η hη * ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ) := by ring
      _ ≤ ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ + min 0 lam * ⟪projAcc μ₀ ΩC hΩC w, w⟫_ℝ :=
          add_le_add le_rfl (mul_le_mul_of_nonpos_left
            (inner_projAcc_self_le_tau1_mul μ₀ ΩC hΩC η hη w) (min_le_left 0 lam))
      _ ≤ ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ + lam * ⟪projAcc μ₀ ΩC hΩC w, w⟫_ℝ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right 0 lam)
            (inner_projAcc_self_nonneg hμ₀ ΩC hΩC w))).trans_eq hsplit.symm
private lemma le_inner_forwardImpedanceOp_norm_sq (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) {η₀ : ℝ}
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), η₀ ≤ η x) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) (w : HL ΩC) :
    η₀ * (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ‖w‖ ^ 2 ≤
      ⟪w, forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam w⟫_ℝ := by
  have hfac := one_add_min_zero_mul_tau1_pos hμ₀ hΩC_ne hη hlam
  calc η₀ * (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ‖w‖ ^ 2
      = (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * (η₀ * ‖w‖ ^ 2) := by ring
    _ ≤ (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ :=
        mul_le_mul_of_nonneg_left (le_inner_projResistivityOp_self hη.memLp hη₀ w) hfac.le
    _ ≤ ⟪w, forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam w⟫_ℝ :=
        le_inner_forwardImpedanceOp_self hμ₀.le hη lam w
/-- Coercivity of `forwardBilinForm` on $H_L(\Omega_C)$ for $\lambda > \lambda_1(\eta)$. -/
theorem isCoercive_forwardBilinForm (hμ₀ : 0 < μ₀) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    IsCoercive (forwardBilinForm μ₀ ΩC hΩC η hη.memLp lam) := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  refine ⟨η₀ * (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη),
    mul_pos hη₀_pos (one_add_min_zero_mul_tau1_pos hμ₀ hΩC_ne hη hlam), fun w ↦ ?_⟩
  rw [forwardBilinForm_apply, mul_assoc, ← sq]
  exact le_inner_forwardImpedanceOp_norm_sq hμ₀ hΩC_ne hη hη₀_ae hlam w
/-- Strict quadratic-form positivity of `forwardImpedanceOp` for $\lambda > \lambda_1(\eta)$. -/
theorem inner_forwardImpedanceOp_self_pos (hμ₀ : 0 < μ₀) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) {w : HL ΩC} (hw : w ≠ 0) :
    0 < ⟪w, forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam w⟫_ℝ :=
  (mul_pos (one_add_min_zero_mul_tau1_pos hμ₀ hΩC_ne hη hlam)
    (inner_projResistivityOp_self_pos hη hw)).trans_le
    (le_inner_forwardImpedanceOp_self hμ₀.le hη lam w)
/-- Positivity of `forwardImpedanceOp` on $H_L(\Omega_C)$ for $\lambda > \lambda_1(\eta)$. -/
theorem isPositive_forwardImpedanceOp (hμ₀ : 0 < μ₀) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' _).mpr
    ⟨isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam, fun w ↦
      (real_inner_comm w _) ▸ (mul_nonneg (one_add_min_zero_mul_tau1_pos hμ₀ hΩC_ne hη hlam).le
        (((ContinuousLinearMap.isPositive_iff' _).mp
          (isPositive_projResistivityOp_of_admissible hη)).2 w)).trans
        (le_inner_forwardImpedanceOp_self hμ₀.le hη lam w)⟩
/-- Sharp characterization: `forwardBilinForm` is coercive iff $\lambda > \lambda_1(\eta)$. -/
theorem isCoercive_forwardBilinForm_iff (hμ₀ : 0 < μ₀) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ} :
    IsCoercive (forwardBilinForm μ₀ ΩC hΩC η hη.memLp lam) ↔
      poleThreshold μ₀ ΩC hΩC η hη < lam := by
  refine ⟨fun hcoerc ↦ ?_, isCoercive_forwardBilinForm hμ₀ hΩC_ne hη⟩
  let j₀ := eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0
  have h1 : ⟪projResistivityOp ΩC η hη.memLp j₀, j₀⟫_ℝ = 1 :=
    (inner_projResistivityOp_eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0 0).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have h2 : ⟪projAcc μ₀ ΩC hΩC j₀, j₀⟫_ℝ = tau1 μ₀ ΩC hΩC η hη :=
    ((inner_projAcc_eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0 0).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)).trans
      (eddyTimeConst_zero_eq_tau1 μ₀ ΩC hΩC hΩC_ne η hη hμ₀)
  have hval : forwardBilinForm μ₀ ΩC hΩC η hη.memLp lam j₀ j₀ =
      1 + lam * tau1 μ₀ ΩC hΩC η hη :=
    (inner_self_add_smul_right j₀ (projResistivityOp ΩC η hη.memLp j₀)
      (projAcc μ₀ ΩC hΩC j₀) lam).trans (congr_arg₂ (· + ·) h1 (congr_arg (lam * ·) h2))
  have hpos : 0 < 1 + lam * tau1 μ₀ ΩC hΩC η hη :=
    hval ▸ pos_of_isCoercive hcoerc (eddyMode_ne_zero μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0)
  rw [poleThreshold_def, div_lt_iff₀ (tau1_pos hμ₀ ΩC hΩC hΩC_ne η hη)]; linarith
/-- Strict positivity of $\|\eta\|_{L^\infty(\Omega_C)}$ on nonempty $\Omega_C$. -/
theorem eLpNorm_top_toReal_pos_of_admissible (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) :
    0 < (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  have hvol_pos : 0 < (volume.restrict (SetLike.coe ΩC)) Set.univ := by
    rw [Measure.restrict_apply_univ]; exact ΩC.isOpen.measure_pos volume hΩC_ne
  have _ : NeZero (volume.restrict (SetLike.coe ΩC)) := ⟨fun h0 ↦ by simp [h0] at hvol_pos⟩
  have hae : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC),
      η₀ ≤ (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal := by
    filter_upwards [hη₀_ae, ae_le_essSup_of_memLp_top hη.memLp] with x hx₁ hx₂
    exact hx₁.trans ((le_abs_self (η x)).trans (Real.norm_eq_abs (η x) ▸ hx₂))
  obtain ⟨_, hx⟩ := hae.exists; exact hη₀_pos.trans_le hx
/-- Lax-Milgram variational existence and uniqueness for `forwardImpedanceOp`. -/
theorem existsUnique_laxMilgram_forwardImpedanceOp (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) (wc : HL ΩC) :
    ∃! v : HL ΩC, ∀ wc' : HL ΩC,
      ⟪wc', forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam v⟫_ℝ = -lam * ⟪wc', wc⟫_ℝ :=
  existsUnique_laxMilgram_aux (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam)
    (isCoercive_forwardBilinForm hμ₀ hΩC_ne hη hlam) (-lam) wc
/-- In the $-\tau^{-1}$ parametrization, $\tau < 0$ or $\tau > \tau_1(\eta)$ gives
$-\tau^{-1} > \lambda_1(\eta)$. -/
theorem poleThreshold_lt_neg_inv (hμ₀ : 0 < μ₀) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) {τ : ℝ} (hτ : τ < 0 ∨ tau1 μ₀ ΩC hΩC η hη < τ) :
    poleThreshold μ₀ ΩC hΩC η hη < -τ⁻¹ := by
  have hτ₁ : 0 < tau1 μ₀ ΩC hΩC η hη := tau1_pos hμ₀ ΩC hΩC hΩC_ne η hη
  rcases hτ with hneg | hgt
  · exact (poleThreshold_neg hμ₀ ΩC hΩC hΩC_ne η hη).trans (neg_pos.mpr (inv_lt_zero.mpr hneg))
  · rw [poleThreshold_def, neg_div, one_div]
    exact neg_lt_neg ((inv_lt_inv₀ (hτ₁.trans hgt) hτ₁).mpr hgt)
end CoercivityAndSolvability

/-- Boundedness estimate for `forwardBilinForm` via $\tau_1(\|\eta\|_{L^\infty})$. -/
theorem abs_forwardBilinForm_le_tau1_const (μ₀ : ℝ) {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : IsAdmissibleResistivity ΩC η)
    (lam : ℝ) (v w : HL ΩC) :
    |forwardBilinForm μ₀ ΩC hΩC η hη.memLp lam v w| ≤
      ‖v‖ * ‖w‖ * ((eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal *
        (1 + |lam| * tau1 μ₀ ΩC hΩC
          (fun _ ↦ (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal)
          (isAdmissibleResistivity_const ΩC
            (eLpNorm_top_toReal_pos_of_admissible hΩC_ne hη)))) := by
  have hc := eLpNorm_top_toReal_pos_of_admissible hΩC_ne hη
  refine (abs_forwardBilinForm_le μ₀ ΩC hΩC η hη.memLp lam v w).trans_eq ?_
  rw [norm_projAcc_eq_mul_tau1_const μ₀ ΩC hΩC hc]; ring

/-! ### Section 3: Lax-Milgram Invertibility and Generalized Eddy-Current Poles -/

section ForwardImpedanceEquiv
variable (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
  (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η)
  (hμ₀ : 0 < μ₀) (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam)

/-- Continuous linear equivalence on $H_L(\Omega_C)$ induced via Lax-Milgram by
`forwardImpedanceOp` for $\lambda > \lambda_1(\eta)$. -/
def forwardImpedanceEquiv : HL ΩC ≃L[ℝ] HL ΩC :=
  (isCoercive_forwardBilinForm hμ₀ hΩC_ne hη hlam).continuousLinearEquivOfBilin
theorem forwardImpedanceEquiv_def : forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam =
    (isCoercive_forwardBilinForm hμ₀ hΩC_ne hη hlam).continuousLinearEquivOfBilin := by rfl
@[simp, grind =] theorem forwardImpedanceEquiv_apply (u : HL ΩC) :
    forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam u =
      forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam u :=
  laxMilgramEquiv_apply_eq (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam)
    (isCoercive_forwardBilinForm hμ₀ hΩC_ne hη hlam) u
/-- Coercing `forwardImpedanceEquiv` to a continuous linear map recovers `forwardImpedanceOp`. -/
theorem coe_forwardImpedanceEquiv :
    (forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam : HL ΩC →L[ℝ] HL ΩC) =
      forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam :=
  ContinuousLinearMap.ext (forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam)
/-- Left-inverse identity for `(forwardImpedanceEquiv ...).symm` on `forwardImpedanceOp`. -/
@[grind =] theorem forwardImpedanceEquiv_symm_apply_apply (u : HL ΩC) :
    (forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm
      (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam u) = u :=
  (congr_arg _ (forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam u).symm).trans
    ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm_apply_apply u)
/-- Right-inverse identity for `forwardImpedanceOp` on `(forwardImpedanceEquiv ...).symm`. -/
@[grind =] theorem forwardImpedanceEquiv_apply_symm_apply (u : HL ΩC) :
    forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam
      ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm u) = u :=
  (forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam _).symm.trans
    ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).apply_symm_apply u)
@[simp] theorem forwardImpedanceEquiv_symm_comp_forwardImpedanceOp :
    ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC) ∘L
      forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam = ContinuousLinearMap.id ℝ (HL ΩC) :=
  ContinuousLinearMap.ext
    (forwardImpedanceEquiv_symm_apply_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam)
@[simp] theorem forwardImpedanceOp_comp_forwardImpedanceEquiv_symm :
    forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam ∘L
      ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC) =
      ContinuousLinearMap.id ℝ (HL ΩC) :=
  ContinuousLinearMap.ext
    (forwardImpedanceEquiv_apply_symm_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam)
/-- Self-adjointness of the inverse impedance operator `(forwardImpedanceEquiv ...).symm`. -/
theorem isSelfAdjoint_forwardImpedanceEquiv_symm : IsSelfAdjoint
    ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC) :=
  isSelfAdjoint_symm_aux (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam) _
    (forwardImpedanceEquiv_apply _ _ _ _ _ _ _ _ _)
@[simp] theorem adjoint_forwardImpedanceEquiv_symm :
    ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC)† =
      ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC) :=
  (isSelfAdjoint_forwardImpedanceEquiv_symm _ _ _ _ _ _ _ _ _).adjoint_eq
/-- Strict quadratic-form positivity of `(forwardImpedanceEquiv ...).symm` on nonzero vectors. -/
theorem inner_forwardImpedanceEquiv_symm_pos {w : HL ΩC} (hw : w ≠ 0) :
    0 < ⟪(forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm w, w⟫_ℝ :=
  inner_symm_pos_aux _ (forwardImpedanceEquiv_apply _ _ _ _ _ _ _ _ _)
    (fun _ hu ↦ inner_forwardImpedanceOp_self_pos hμ₀ hΩC_ne hη hlam hu) hw
/-- Positivity of the inverse impedance operator `(forwardImpedanceEquiv ...).symm`. -/
theorem isPositive_forwardImpedanceEquiv_symm :
    ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm :
      HL ΩC →L[ℝ] HL ΩC).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' _).mpr
    ⟨isSelfAdjoint_forwardImpedanceEquiv_symm _ _ _ _ _ _ _ _ _, fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      · exact (inner_forwardImpedanceEquiv_symm_pos _ _ _ _ _ _ _ _ _ hw).le⟩
/-- Explicit resolvent norm bound on `(forwardImpedanceEquiv ...).symm` when $\eta \ge \eta_0$. -/
theorem norm_forwardImpedanceEquiv_symm_le {η₀ : ℝ} (hη₀_pos : 0 < η₀)
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), η₀ ≤ η x) :
    ‖((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC)‖ ≤
      (η₀ * (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη))⁻¹ :=
  norm_symm_le_aux _ (forwardImpedanceEquiv_apply _ _ _ _ _ _ _ _ _)
    (mul_pos hη₀_pos (one_add_min_zero_mul_tau1_pos hμ₀ hΩC_ne hη hlam))
    (le_inner_forwardImpedanceOp_norm_sq hμ₀ hΩC_ne hη hη₀ hlam)
end ForwardImpedanceEquiv

/-- Invertibility of `forwardImpedanceOp` whenever $\lambda > \lambda_1(\eta)$. -/
theorem isUnit_forwardImpedanceOp {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC : Opens (EuclideanSpace ℝ (Fin 3))} {hΩC : Bornology.IsBounded (SetLike.coe ΩC)}
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    IsUnit (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam) := by
  let e := forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam
  exact ⟨⟨(e : HL ΩC →L[ℝ] HL ΩC), (e.symm : HL ΩC →L[ℝ] HL ΩC),
    ContinuousLinearMap.ext e.apply_symm_apply, ContinuousLinearMap.ext e.symm_apply_apply⟩,
    coe_forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam⟩
/-- Invertibility of $\mathcal{P}_C (\eta \mathcal{I} - \tau^{-1} \mathcal{A}_{cc}) \mathcal{P}_C$
whenever $\tau < 0$ or $\tau > \tau_1(\eta)$. -/
theorem isUnit_forwardImpedanceOp_neg_inv {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC : Opens (EuclideanSpace ℝ (Fin 3))} {hΩC : Bornology.IsBounded (SetLike.coe ΩC)}
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : IsAdmissibleResistivity ΩC η) {τ : ℝ} (hτ : τ < 0 ∨ tau1 μ₀ ΩC hΩC η hη < τ) :
    IsUnit (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp (-τ⁻¹)) :=
  isUnit_forwardImpedanceOp hμ₀ hΩC_ne hη (poleThreshold_lt_neg_inv hμ₀ hΩC_ne hη hτ)

section SpectralPoles
variable (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
  (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)
/-- At $\lambda = -1 / \tau_n(\eta)$, `eddyMode` lies in the kernel of `forwardImpedanceOp`. -/
theorem forwardImpedanceOp_eddyMode_pole (n : ℕ) :
    forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp (-1 / eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)
      (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) = 0 := by
  have hτ := (eddyTimeConst_pos μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n).ne'
  rw [forwardImpedanceOp_apply, projAcc_eddyMode, smul_smul, div_mul_cancel₀ (-1) hτ,
    neg_one_smul, add_neg_cancel]
/-- Non-invertibility of `forwardImpedanceOp` at every spectral pole $-1 / \tau_n(\eta)$. -/
theorem not_isUnit_forwardImpedanceOp_eddyTimeConst_pole (n : ℕ) :
    ¬ IsUnit (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp
        (-1 / eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)) :=
  not_isUnit_of_apply_eq_zero (eddyMode_ne_zero _ _ _ _ _ _ _ n)
    (forwardImpedanceOp_eddyMode_pole _ _ _ _ _ _ _ n)
end SpectralPoles

/-- Non-invertibility of `forwardImpedanceOp` at the leading pole threshold $\lambda_1(\eta)$. -/
theorem not_isUnit_forwardImpedanceOp_poleThreshold (μ₀ : ℝ)
    (ΩC : Opens (EuclideanSpace ℝ (Fin 3))) (hΩC : Bornology.IsBounded (SetLike.coe ΩC))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀) :
    ¬ IsUnit (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp (poleThreshold μ₀ ΩC hΩC η hη)) := by
  rw [poleThreshold_def, ← eddyTimeConst_zero_eq_tau1 μ₀ ΩC hΩC hΩC_ne η hη hμ₀]
  exact not_isUnit_forwardImpedanceOp_eddyTimeConst_pole μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0

/-! ### Section 4: Transfer Operator $\mathcal{H}_\eta$, Symmetry, Positivity, and Uniqueness -/

section TransferOperator
variable (μ₀ : ℝ) (ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
  (hΩC_ne : (SetLike.coe ΩC).Nonempty)
  (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)

/-- MQS transfer operator $\mathcal{H}_\eta(\lambda)$ on $H_L(\Omega_S)$ for
$\lambda > \lambda_1(\eta)$. -/
def transferOp (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) : HL ΩS →L[ℝ] HL ΩS :=
  (lam • projAsc μ₀ ΩC ΩS hΩC hΩS) ∘L
    ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC) ∘L
    (lam • projAcs μ₀ ΩC ΩS hΩC hΩS)
theorem transferOp_def (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam =
      (lam • projAsc μ₀ ΩC ΩS hΩC hΩS) ∘L
        ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC) ∘L
        (lam • projAcs μ₀ ΩC ΩS hΩC hΩS) := by rfl
@[simp, grind =] theorem transferOp_apply (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam)
    (u : HL ΩS) : transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam u =
      lam • projAsc μ₀ ΩC ΩS hΩC hΩS ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam
        hlam).symm (lam • projAcs μ₀ ΩC ΩS hΩC hΩS u)) := by rfl
/-- Symmetric operator-congruence factorization $\mathcal{H}_\eta(\lambda) = B^\dagger Z^{-1} B$
with $B = -\lambda \mathcal{P}_C \mathcal{A}_{cs}$. -/
theorem transferOp_eq_adjoint_conj (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam =
      ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS)† ∘L
        ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm : HL ΩC →L[ℝ] HL ΩC) ∘L
        ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS) :=
  sandwich_eq_adjoint_conj (adjoint_projAcs μ₀ ΩC ΩS hΩC hΩS) _ lam
/-- Bilinear pairing representation of `transferOp` via $B = -\lambda \mathcal{P}_C
\mathcal{A}_{cs}$. -/
theorem inner_transferOp_eq (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam)
    (u v : HL ΩS) :
    ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam u, v⟫_ℝ =
      ⟪(forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm
          ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS u), (-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS v⟫_ℝ :=
  inner_sandwich_eq (adjoint_projAcs μ₀ ΩC ΩS hΩC hΩS) _ lam u v
/-- Factored $\lambda^2$-homogeneous inner-product formula for `transferOp`. -/
theorem inner_transferOp_eq_sq_mul (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam)
    (u v : HL ΩS) :
    ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam u, v⟫_ℝ =
      lam ^ 2 * ⟪(forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm
        (projAcs μ₀ ΩC ΩS hΩC hΩS u), projAcs μ₀ ΩC ΩS hΩC hΩS v⟫_ℝ :=
  inner_sandwich_eq_sq_mul (adjoint_projAcs μ₀ ΩC ΩS hΩC hΩS) _ lam u v
/-- `transferOp` is self-adjoint on $H_L(\Omega_S)$. -/
theorem isSelfAdjoint_transferOp (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    IsSelfAdjoint (transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam) := by
  rw [transferOp_eq_adjoint_conj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam,
    ← ContinuousLinearMap.comp_assoc]
  exact (isSelfAdjoint_forwardImpedanceEquiv_symm
    μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).adjoint_conj ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS)
@[simp] theorem adjoint_transferOp (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    (transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam)† =
      transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam :=
  (isSelfAdjoint_transferOp _ _ _ _ _ _ _ _ _ lam hlam).adjoint_eq
/-- `transferOp` is a positive semi-definite operator on $H_L(\Omega_S)$. -/
theorem isPositive_transferOp (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    (transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' _).mpr
    ⟨isSelfAdjoint_transferOp _ _ _ _ _ _ _ _ _ lam hlam, fun u ↦
      (inner_transferOp_eq_sq_mul _ _ _ _ _ _ _ _ _ lam hlam u u).symm ▸
        mul_nonneg (sq_nonneg lam) (((ContinuousLinearMap.isPositive_iff' _).mp
          (isPositive_forwardImpedanceEquiv_symm μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam)).2 _)⟩
/-- Strict quadratic-form positivity of `transferOp` when $\lambda \ne 0$ and
$\mathcal{P}_C \mathcal{A}_{cs} u \ne 0$. -/
theorem inner_transferOp_self_pos {lam : ℝ} (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam)
    (hlam_ne : lam ≠ 0) {u : HL ΩS} (hu : projAcs μ₀ ΩC ΩS hΩC hΩS u ≠ 0) :
    0 < ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam u, u⟫_ℝ :=
  (inner_transferOp_eq_sq_mul _ _ _ _ _ _ _ _ _ lam hlam u u).symm ▸ mul_pos
    (sq_pos_of_ne_zero hlam_ne) (inner_forwardImpedanceEquiv_symm_pos _ _ _ _ _ _ _ lam hlam hu)
/-- At $\lambda = 0$, the transfer operator vanishes identically. -/
@[simp] theorem transferOp_zero (hlam : poleThreshold μ₀ ΩC hΩC η hη < 0) :
    transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ 0 hlam = 0 := by
  rw [transferOp_def, zero_smul, ContinuousLinearMap.zero_comp]
/-- Operator-norm bound for `transferOp` via `projAsc`, `forwardImpedanceEquiv`, and `projAcs`. -/
theorem norm_transferOp_le (lam : ℝ) (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    ‖transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam‖ ≤
      lam ^ 2 * ‖projAsc μ₀ ΩC ΩS hΩC hΩS‖ *
        ‖((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm :
          HL ΩC →L[ℝ] HL ΩC)‖ * ‖projAcs μ₀ ΩC ΩS hΩC hΩS‖ :=
  norm_sandwich_le _ _ _ lam
/-- Governing input-to-reaction relation satisfied by `transferOp`. -/
theorem transferOp_apply_of_forwardImpedanceOp_eq (lam : ℝ)
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) {jS : HL ΩS} {j : HL ΩC}
    (hj : forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam j =
      -lam • projAcs μ₀ ΩC ΩS hΩC hΩS jS) :
    transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam jS =
      -lam • projAsc μ₀ ΩC ΩS hΩC hΩS j :=
  sandwich_apply_of_eq _ (forwardImpedanceEquiv_apply _ _ _ _ _ _ _ lam hlam) _ _ lam hj
/-- Any operator realizing the MQS source-to-reaction mapping coincides with `transferOp`. -/
theorem eq_transferOp_of_forall_forwardImpedanceOp_eq (lam : ℝ)
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) {H : HL ΩS →L[ℝ] HL ΩS}
    (hH : ∀ (jS : HL ΩS) (j : HL ΩC),
      forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam j = -lam • projAcs μ₀ ΩC ΩS hΩC hΩS jS →
      H jS = -lam • projAsc μ₀ ΩC ΩS hΩC hΩS j) :
    H = transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam :=
  eq_sandwich_of_forall_eq _ (forwardImpedanceEquiv_apply _ _ _ _ _ _ _ lam hlam) _ _ lam hH
end TransferOperator

/-- Existence and uniqueness of the MQS transfer operator $\mathcal{H}_\eta(\lambda)$ on
$H_L(\Omega_S)$ whenever $\eta \in L^\infty_+(\Omega_C)$ and $\lambda > -1 / \tau_1(\eta)$. -/
theorem existsUnique_transferOp {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : IsAdmissibleResistivity ΩC η) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    ∃! H : HL ΩS →L[ℝ] HL ΩS, ∀ (jS : HL ΩS) (j : HL ΩC),
      forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam j = -lam • projAcs μ₀ ΩC ΩS hΩC hΩS jS →
      H jS = -lam • projAsc μ₀ ΩC ΩS hΩC hΩS j :=
  ⟨transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam,
    fun _ _ hj ↦ transferOp_apply_of_forwardImpedanceOp_eq _ _ _ _ _ _ _ _ _ lam hlam hj,
    fun _ hH ↦ eq_transferOp_of_forall_forwardImpedanceOp_eq _ _ _ _ _ _ _ _ _ lam hlam hH⟩

/-- Concrete 3D nondegeneracy witness: on vertically separated open unit balls
$\Omega_C = B(0, 1)$ and $\Omega_S = B((0, 0, 3), 1)$, for every $\eta \in L^\infty_+(\Omega_C)$
and $\lambda > \lambda_1(\eta)$ with $\lambda \ne 0$, `transferOp` is nonzero and has strictly
positive energy on a toroidal coil mode in $H_L(\Omega_S)$. -/
theorem exists_inner_transferOp_self_pos_coaxial_balls {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    ∀ (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η)
      (lam : ℝ) (hlam : poleThreshold μ₀ ΩC Metric.isBounded_ball η hη < lam), lam ≠ 0 →
      ∃ jS : HL ΩS,
        0 < ⟪transferOp μ₀ ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball
          ⟨0, Metric.mem_ball_self zero_lt_one⟩ η hη hμ₀ lam hlam jS, jS⟫_ℝ ∧
        transferOp μ₀ ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball
          ⟨0, Metric.mem_ball_self zero_lt_one⟩ η hη hμ₀ lam hlam ≠ 0 := by
  intro ΩC ΩS η hη lam hlam hlam_ne
  obtain ⟨jS, _, _, hjS_ne⟩ := exists_projAcs_ne_zero_coaxial_balls hμ₀
  have hpos := inner_transferOp_self_pos μ₀ ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ η hη hμ₀ hlam hlam_ne hjS_ne
  refine ⟨jS, hpos, fun h0 ↦ ?_⟩
  rw [h0, zero_apply, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

end Papers.arxiv_2505_08959

end
